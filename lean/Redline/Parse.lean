import Redline.Model

/-!
# Reading `redline-guard v0` files

The text format `crates/redline-model/src/io.rs` writes, so the Lean spec runs on the
exact guards the Rust side trains, certifies and commits to.
-/

namespace Redline

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def hexBytes : List Char → Except String (List Nat)
  | [] => .ok []
  | a :: b :: rest => match hexDigit a, hexDigit b with
    | some x, some y => return (16 * x + y) :: (← hexBytes rest)
    | _, _ => .error "bad hex digit"
  | _ => .error "odd-length hex"

/-- Bytes from lowercase hex, with `-` for none. -/
def fromHex (s : String) : Except String (List Nat) := if s == "-" then .ok [] else hexBytes s.toList

def parseInt (s : String) : Except String Int :=
  match s.toInt? with
  | some v => .ok v
  | none => .error s!"bad integer {s}"

def parseNat (s : String) : Except String Nat :=
  match s.toNat? with
  | some v => .ok v
  | none => .error s!"bad number {s}"

def words (line : String) : List String := (line.splitOn " ").filter (· ≠ "")

/-- Parse a guard. Weights become array lookups. -/
def parseModel (text : String) : Except String Model := do
  let lines := (text.splitOn "\n").map (·.trimAscii.toString) |>.filter (· ≠ "")
  if lines.head? != some "redline-guard v0" then throw "missing header redline-guard v0"
  let field (key : String) : Except String (Array Int) :=
    match lines.find? (fun l => (words l).head? == some key) with
    | some l => ((words l).drop 1).toArray.mapM parseInt
    | none => throw s!"missing field {key}"
  let one (key : String) : Except String Nat := do
    let v ← field key
    if h : v.size = 1 then
      if 0 ≤ v[0] then return v[0].toNat else throw s!"{key} is negative"
    else throw s!"{key}: expected one value"
  let width ← one "width"
  let channels ← one "channels"
  let hidden ← one "hidden"
  let maxLen ← one "max_len"
  let convShift ← one "conv_shift"
  let shift1 ← one "shift1"
  let table ← field "table"
  let convBias ← field "conv_bias"
  let w1 ← field "w1"
  let b1 ← field "b1"
  let w2 ← field "w2"
  let b2 ← field "b2"
  if table.size != channels * width * 256 ∨ convBias.size != channels ∨ w1.size != hidden * channels
      ∨ b1.size != hidden ∨ w2.size != hidden ∨ b2.size != 1 then
    throw "a weight field has the wrong length"
  return {
    width, channels, hidden, maxLen, convShift, shift1
    table := fun c j t => table.getD ((c * width + j) * 256 + t) 0
    convBias := fun c => convBias.getD c 0
    w1 := fun h c => w1.getD (h * channels + c) 0
    b1 := fun h => b1.getD h 0
    w2 := fun h => w2.getD h 0
    b2 := b2.getD 0 0 }

end Redline
