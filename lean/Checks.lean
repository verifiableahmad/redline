import Redline

/-!
# Checks that `lake build` runs

**Axioms.** Every theorem below depends on Lean's three standard axioms at most:
`propext`, `Classical.choice` (which `omega` and `decide` bring in) and `Quot.sound`. A
`sorry` shows up as `sorryAx`, and a new axiom by name. Either changes the message, so
the build fails.

**The parser.** `Parse.lean` is part of what the differential test trusts: a wrong parse
that matched a wrong Rust writer would go unseen there. So here it reads a guard written
by hand, whose logits are worked out by hand below, and `modelOf` reads the same guard
in commitment order.
-/

open Redline

/-- info: 'Redline.Model.certify_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.certify_sound

/-- info: 'Redline.certify_sound_exact_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certify_sound_exact_columns

/-- info: 'Redline.Field.signed_range_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Field.signed_range_sound

/-- info: 'Redline.Field.range_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Field.range_sound

/-- info: 'Redline.Field.floor_shift_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Field.floor_shift_sound

/-- info: 'Redline.Field.act_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Field.act_sound

/-- info: 'Redline.Field.floor_div_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Field.floor_div_sound

/-- info: 'Redline.Field.select_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Field.select_sound

/-- info: 'Redline.Shape.WellFormed.conv_room' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Shape.WellFormed.conv_room

/-- info: 'Redline.Shape.WellFormed.hidden_room' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Shape.WellFormed.hidden_room

/-- info: 'Redline.Shape.WellFormed.pool_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shape.WellFormed.pool_room

/-- info: 'Redline.conv_act_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conv_act_sound

/-- info: 'Redline.Valid.certified_and_accurate' depends on axioms: [propext] -/
#guard_msgs in #print axioms Valid.certified_and_accurate

/-! ## A guard by hand

Width 2, two channels, one hidden unit, no shifts. The table is zero except three
entries: `table[0][0][a] = 10`, `table[0][1][b] = 5` and `table[1][0][b] = 7`. Then
conv_bias (1, 0), w1 (2, 1), b1 −3, w2 1, b2 −18. So for a window (s, t),
pre₀ = 1 + [s = a]·10 + [t = b]·5, pre₁ = [s = b]·7, and
z = −18 + max(0, −3 + 2·p₀ + p₁).

| input | windows (pre₀, pre₁) | pool (p₀, p₁) | z |
|---|---|---|---|
| `ab` | (a, b): (16, 0) | (16, 0) | −18 + 29 = 11 |
| `ba` | (b, a): (1, 7) | (1, 7) | −18 + 6 = −12 |
| `bb` | (b, b): (6, 7) | (6, 7) | −18 + 16 = −2 |
| `a` | (a, pad): (11, 0) | (11, 0) | −18 + 19 = 1 |
| `aab` | (a, a): (11, 0), (a, b): (16, 0) | (⌊27 / 2⌋, 0) = (13, 0) | −18 + 23 = 5 |
| `aaaaa` | longer than max_len 4 | | none (flagged) |

Index (c·width + j)·256 + t, so the three entries sit at 97, 256 + 98 and 512 + 98.
-/

def handTable : List Int :=
  (List.range 1024).map fun k =>
    if k = 97 then 10 else if k = 256 + 98 then 5 else if k = 512 + 98 then 7 else 0

def handGuard : String :=
  "redline-guard v0\nwidth 2\nchannels 2\nhidden 1\nmax_len 4\nconv_shift 0\nshift1 0\n" ++
  "table " ++ " ".intercalate (handTable.map toString) ++
  "\nconv_bias 1 0\nw1 2 1\nb1 -3\nw2 1\nb2 -18\n"

def handShape : Shape :=
  { width := 2, channels := 2, hidden := 1, maxLen := 4, convShift := 0, shift1 := 0, weightBits := 5 }

/-- table, conv_bias, w1, b1, w2, b2. -/
def handWeights : Array Int := (handTable ++ [1, 0, 2, 1, -3, 1, -18]).toArray

def str (s : String) : Bytes := s.toList.toArray.map Char.toNat

def handCases : List (String × Option Int) :=
  [("ab", some 11), ("ba", some (-12)), ("bb", some (-2)), ("a", some 1), ("aab", some 5),
    ("aaaaa", none)]

#guard match parseModel handGuard with
  | .ok m => handCases.all fun (s, z) => m.logit (str s) == z
  | .error _ => false

#guard handCases.all fun (s, z) => (modelOf handShape handWeights).logit (str s) == z

#guard decide handShape.WellFormed ∧ handWeights.size = handShape.numWeights

-- Malformed files are refused.
#guard (parseModel (handGuard.replace "redline-guard v0" "redline-guard v9")).toOption.isNone
#guard (parseModel (handGuard.replace "\nb2 -18" "\nb2 -18 4")).toOption.isNone
#guard (parseModel (handGuard.replace "\nw1 2 1" "\nw1 2 1 1")).toOption.isNone
#guard (parseModel (handGuard.replace "\nmax_len 4" "\nmax_len -4")).toOption.isNone
