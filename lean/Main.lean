import Redline

/-!
`redline-lean MODEL VECTORS`: differential test of the Lean spec against Rust.

`redline lean-vectors` exports, for one guard, logits and interval bounds computed by
the Rust implementation. This executable recomputes each with the Lean definitions
(`Model.logit`, `Model.bound`, `Model.radius` with the exact `columns`) and reports
every disagreement. The theorems are about the Lean definitions; this is the evidence
that the Rust code computes the same functions.

```text
redline-vectors v0
alphabet <hex bytes of Σ>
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
  | "redline-vectors v0" :: alpha :: rest =>
    let σ ← match words alpha with
      | ["alphabet", hex] => IO.ofExcept (fromHex hex)
      | _ => throw (IO.userError "expected an alphabet line")
    let mut bad := 0
    let mut counts : List (String × Nat) := []
    for line in rest do
      let kind := (words line).headD ""
      counts := match counts.lookup kind with
        | some n => (kind, n + 1) :: counts.filter (·.1 != kind)
        | none => (kind, 1) :: counts
      match ← IO.ofExcept (checkLine m σ line) with
      | none => pure ()
      | some msg =>
        bad := bad + 1
        if bad ≤ 10 then IO.eprintln s!"MISMATCH {msg}"
    let summary := ", ".intercalate (counts.reverse.map fun (k, n) => s!"{n} {k}")
    if bad == 0 then
      IO.println s!"agree: {summary}"
      return 0
    else
      IO.eprintln s!"{bad} mismatches out of {rest.length} ({summary})"
      return 1
  | _ => throw (IO.userError "expected a redline-vectors v0 file")

def main (args : List String) : IO UInt32 := do
  match args with
  | [model, vectors] => run model vectors
  | _ =>
    IO.eprintln "usage: redline-lean MODEL VECTORS"
    return 2
