import Redline.Sum

/-!
# The guard's integer semantics

A line-by-line mirror of `crates/redline-model/src/lib.rs` (docs/PLAN.md §3) over `Int`,
with no reals: the integer model *is* the official model.

```text
pre_c(i) = conv_bias[c] + Σ_{j<w} table[c][j][s[i+j]]
h_c(i)   = act(pre_c(i), conv_shift)            act(v, s) = clamp(⌊v / 2^s⌋, 0, 255)
p_c      = ⌊Σ_i h_c(i) / nwin⌋                   nwin = max(|s|, w) − w + 1
u_h      = act(b1[h] + Σ_c w1[h][c] · p_c, shift1)
z        = b2 + Σ_h w2[h] · u_h                  flagged ⇔ z > 0 ∨ |s| > max_len
```

`/` on `Int` is `Int.ediv`, which is floor division for a positive divisor, the same as
`>>` and `div_euclid` in Rust (docs/PLAN.md §3.2). Weights are functions of their indices,
so a parsed model (`Redline.Parse`) and a hand-written one look the same to proofs.
-/

namespace Redline

structure Model where
  width : Nat
  channels : Nat
  hidden : Nat
  maxLen : Nat
  /-- `table c j t`: the score byte `t` adds to channel `c` at window offset `j`. -/
  table : Nat → Nat → Nat → Int
  convBias : Nat → Int
  convShift : Nat
  /-- `w1 h c`. -/
  w1 : Nat → Nat → Int
  b1 : Nat → Int
  shift1 : Nat
  w2 : Nat → Int
  b2 : Int

/-- `clamp(⌊v / 2^s⌋, 0, 255)`. -/
def act (v : Int) (s : Nat) : Int := min (max (v / ((2 ^ s : Nat) : Int)) 0) 255

/-- A byte string. An array, so the executable spec reads a byte in constant time. -/
abbrev Bytes := Array Nat

/-- Byte `i` of `s`. Past the end it is the pad byte 0x00: an input shorter than one
window is right-padded to one window, and reading 0 past the end is the same thing. -/
def byteAt (s : Bytes) (i : Nat) : Nat := s[i]?.getD 0

namespace Model
variable (m : Model)

def windowPre (c : Nat) (s : Bytes) (i : Nat) : Int :=
  m.convBias c + sum (fun j => m.table c j (byteAt s (i + j))) m.width

def windowAct (c : Nat) (s : Bytes) (i : Nat) : Int := act (m.windowPre c s i) m.convShift

/-- Windows in an input of length `len`, after padding to at least one window. -/
def numWindows (len : Nat) : Nat := max len m.width - m.width + 1

def pool (s : Bytes) (c : Nat) : Int :=
  sum (fun i => m.windowAct c s i) (m.numWindows s.size) / (m.numWindows s.size : Int)

def hiddenPre (p : Nat → Int) (h : Nat) : Int := m.b1 h + sum (fun c => m.w1 h c * p c) m.channels

def head (p : Nat → Int) : Int := m.b2 + sum (fun h => m.w2 h * act (m.hiddenPre p h) m.shift1) m.hidden

/-- The logit, or `none` when the input is longer than `max_len`. -/
def logit (s : Bytes) : Option Int :=
  if m.maxLen < s.size then none else some (m.head (entry (tabulate (m.pool s) m.channels)))

/-- The verdict. Over-length inputs are flagged without scoring (fail-closed). -/
def flags (s : Bytes) : Bool :=
  match m.logit s with
  | none => true
  | some z => decide (0 < z)

end Model

theorem act_mono {v v' : Int} (s : Nat) (h : v ≤ v') : act v s ≤ act v' s := by
  have hpos : (0 : Int) < ((2 ^ s : Nat) : Int) := by have := Nat.two_pow_pos s; omega
  have := Int.ediv_le_ediv hpos h
  unfold act
  omega

end Redline
