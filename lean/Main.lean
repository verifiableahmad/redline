import Redline

/-!
`redline-lean MODEL VECTORS`: differential test of the Lean spec against Rust.

`redline lean-vectors` exports, for one guard, logits and interval bounds computed by
the Rust implementation. This executable recomputes each with the Lean definitions
(`Model.logit`, `Model.bound`, `Model.radius` with the exact `columns`) and reports
every disagreement. The theorems are about the Lean definitions; this is the evidence
that the Rust code computes the same functions.

Each vector is recomputed twice: on the parsed guard file, and on `modelOf shape weights`,
the guard the committed form describes (`Redline.Claims`). The second pins the weight
order the claims use to the one Rust commits.

```text
redline-vectors v1
alphabet <hex bytes of Σ>
shape  <width channels hidden max_len conv_shift shift1 weight_bits>
weights <every weight, in commitment order>
logit  <hex s, or - if empty> <z | none> <flagged: 0 | 1>
bound  <hex x> <k> <failclosed | lo hi>
radius <hex x> <d> <r>
```
-/

open Redline

def showBound : SuffixBound → String
  | .failClosed => "failclosed"
  | .logit lo hi => s!"{lo} {hi}"

def checkLine (m : Model) (σ : List Nat) (line : String) : Except String (Option String) := do
  match words line with
  | ["logit", s, z, flag] =>
    let s := (← fromHex s).toArray
    let got := match m.logit s with
      | none => "none"
      | some z => toString z
    let got := s!"{got} {if m.flags s then 1 else 0}"
    let want := s!"{z} {flag}"
    return if got == want then none else some s!"logit {s}: lean {got}, rust {want}"
  | "bound" :: x :: k :: want =>
    let got := showBound (m.bound (columns m σ) (← fromHex x).toArray (← parseNat k))
    let want := " ".intercalate want
    return if got == want then none else some s!"bound {x} k={k}: lean {got}, rust {want}"
  | ["radius", x, d, want] =>
    let got := toString (m.radius (columns m σ) (← fromHex x).toArray (← parseNat d))
    return if got == want then none else some s!"radius {x} d={d}: lean {got}, rust {want}"
  | _ => throw s!"bad vector line {line}"

def run (modelPath vectorsPath : String) : IO UInt32 := do
  let m ← IO.ofExcept (parseModel (← IO.FS.readFile modelPath))
  let lines := ((← IO.FS.readFile vectorsPath).splitOn "\n").map (·.trimAscii.toString) |>.filter (· ≠ "")
  match lines with
  | "redline-vectors v1" :: alpha :: shapeLine :: weightLine :: rest =>
    let σ ← match words alpha with
      | ["alphabet", hex] => IO.ofExcept (fromHex hex)
      | _ => throw (IO.userError "expected an alphabet line")
    let shape : Shape ← match words shapeLine with
      | "shape" :: vs => do
        match ← IO.ofExcept (vs.mapM parseNat) with
        | [width, channels, hidden, maxLen, convShift, shift1, weightBits] =>
          pure { width, channels, hidden, maxLen, convShift, shift1, weightBits }
        | _ => throw (IO.userError "expected seven shape values")
      | _ => throw (IO.userError "expected a shape line")
    let w ← match words weightLine with
      | "weights" :: vs => IO.ofExcept (vs.toArray.mapM parseInt)
      | _ => throw (IO.userError "expected a weights line")
    -- The committed form must describe the parsed guard: same shape, same weights in
    -- commitment order. Every vector below is checked against both.
    unless decide shape.WellFormed do throw (IO.userError s!"shape {repr shape} is not well-formed")
    unless w.size == shape.numWeights do
      throw (IO.userError s!"{w.size} weights, the shape needs {shape.numWeights}")
    unless shape.width == m.width && shape.channels == m.channels && shape.hidden == m.hidden &&
        shape.maxLen == m.maxLen && shape.convShift == m.convShift && shape.shift1 == m.shift1 do
      throw (IO.userError "the shape line doesn't match the guard file")
    let committed := modelOf shape w
    let mut bad := 0
    let mut counts : List (String × Nat) := []
    for line in rest do
      let kind := (words line).headD ""
      counts := match counts.lookup kind with
        | some n => (kind, n + 1) :: counts.filter (·.1 != kind)
        | none => (kind, 1) :: counts
      for (model, which) in [(m, ""), (committed, " (modelOf)")] do
        match ← IO.ofExcept (checkLine model σ line) with
        | none => pure ()
        | some msg =>
          bad := bad + 1
          if bad ≤ 10 then IO.eprintln s!"MISMATCH{which} {msg}"
    let summary := ", ".intercalate (counts.reverse.map fun (k, n) => s!"{n} {k}")
    if bad == 0 then
      IO.println s!"agree: {summary}"
      return 0
    else
      IO.eprintln s!"{bad} mismatches out of {rest.length} ({summary})"
      return 1
  | _ => throw (IO.userError "expected a redline-vectors v1 file")

def main (args : List String) : IO UInt32 := do
  match args with
  | [model, vectors] => run model vectors
  | _ =>
    IO.eprintln "usage: redline-lean MODEL VECTORS"
    return 2
