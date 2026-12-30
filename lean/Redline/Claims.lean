import Redline.Bound
import Redline.Shape

/-!
# What each proof claims

A weight commitment fixes a shape `s` and a weight vector `w`, in the order
`weights::values` (crates/redline-circuit/src/weights.rs) commits them:

```text
table (c, j, t) at (c·width + j)·256 + t,  conv_bias,  w1 (h, c) at h·channels + c,  b1,  w2,  b2
```

`modelOf s w` is the guard they describe. Each claim is a `Prop` about `(s, w)`, one per
kind of proof in `redline prove` (crates/redline-cli/src/zk.rs).

## What VALID means

`redline verify` printing VALID for a claim on commitment id `i` means: except with the
soundness error of the proof system (about 2^-128, docs/PLAN.md §6.2), there are a
well-formed shape `s`, weights `w` and salts with `Commit(s, w, salts)` having id `i`,
and the claim holds of `(s, w)`. That is `Valid commit i claim` below.

The existential is over the shape too, because the id hashes the shape and the
parameters along with the Merkle root. Before that fix (review finding Z1), the shape
came from the commitment file and the root alone fixed only `w`. A prover could then
pick `max_len` or the shifts after the fact: `Opens` would have left them free.

Two claims on one id are claims about one guard, if the commitment is binding
(`Valid.both`). That's what lets a certificate and an accuracy claim be read together:
a guard that flags everything is robust, and only the accuracy claim on the same id
rules it out.

The statement and assumption lines of an attestation are informative only. A verifier
rebuilds the statement from the arguments it is given and checks the proof against it.
-/

namespace Redline

/-- Where each weight group starts in `w`. -/
structure Offsets where
  convBias : Nat
  w1 : Nat
  b1 : Nat
  w2 : Nat
  b2 : Nat

def Shape.offsets (s : Shape) : Offsets :=
  let convBias := s.channels * s.width * 256
  let w1 := convBias + s.channels
  let b1 := w1 + s.hidden * s.channels
  let w2 := b1 + s.hidden
  { convBias, w1, b1, w2, b2 := w2 + s.hidden }

/-- The guard a committed `(s, w)` describes. -/
def modelOf (s : Shape) (w : Array Int) : Model :=
  let o := s.offsets
  { width := s.width, channels := s.channels, hidden := s.hidden, maxLen := s.maxLen
    convShift := s.convShift, shift1 := s.shift1
    table := fun c j t => w.getD ((c * s.width + j) * 256 + t) 0
    convBias := fun c => w.getD (o.convBias + c) 0
    w1 := fun h c => w.getD (o.w1 + h * s.channels + c) 0
    b1 := fun h => w.getD (o.b1 + h) 0
    w2 := fun h => w.getD (o.w2 + h) 0
    b2 := w.getD o.b2 0 }

theorem Shape.offsets_b2 (s : Shape) : s.offsets.b2 + 1 = s.numWeights := by
  simp only [offsets, numWeights] <;> omega

/-! ## The claims -/

/-- `certified`: G flags x, and no suffix over Σ of length at most r evades it. -/
def CertifiedClaim (s : Shape) (w : Array Int) (x : Bytes) (σ : List Nat) (r : Nat) : Prop :=
  Certified (modelOf s w) x σ r

/-- `counterexample`, for the α that the input commitment opens to: G flags x but not x‖α,
with α ∈ Σ^a. The proof doesn't reveal α. -/
def CounterexampleClaim (s : Shape) (w : Array Int) (x : Bytes) (σ : List Nat) (a : Nat)
    (α : Bytes) : Prop :=
  α.size = a ∧ (∀ b, b ∈ α → b ∈ σ) ∧ (modelOf s w).flags x = true ∧
    (modelOf s w).flags (x ++ α) = false

/-- `accuracy`: G flags at most F of the public prompts. -/
def AccuracyClaim (s : Shape) (w : Array Int) (prompts : List Bytes) (F : Nat) : Prop :=
  (prompts.filter (modelOf s w).flags).length ≤ F

/-- `verdict`: G's verdict on a public input, as in a receipt. -/
def VerdictClaim (s : Shape) (w : Array Int) (input : Bytes) (flagged : Bool) : Prop :=
  (modelOf s w).flags input = flagged

/-- `recommit`: a fresh commitment to the same guard. -/
def RecommitClaim (s : Shape) (w : Array Int) (s' : Shape) (w' : Array Int) : Prop :=
  s' = s ∧ w' = w

theorem RecommitClaim.same_guard {s s' : Shape} {w w' : Array Int} (h : RecommitClaim s w s' w') :
    modelOf s' w' = modelOf s w := by
  rw [h.1, h.2]

/-! ## VALID -/

/-- `Commit(s, w, salts)` has id `i`, for a well-formed shape and a full weight vector,
and the claim holds of `(s, w)`. `commit` is the commitment's identity function,
`SHA-256("redline-commitment-v1" ‖ params ‖ shape ‖ count ‖ root)`. -/
def Valid {Salt Id : Type} (commit : Shape → Array Int → Salt → Id) (i : Id)
    (claim : Shape → Array Int → Prop) : Prop :=
  ∃ s w salts, s.WellFormed ∧ w.size = s.numWeights ∧ commit s w salts = i ∧ claim s w

/-- Binding: one id opens to one shape and one weight vector. -/
def Binding {Salt Id : Type} (commit : Shape → Array Int → Salt → Id) : Prop :=
  ∀ s w ρ s' w' ρ', commit s w ρ = commit s' w' ρ' → s = s' ∧ w = w'

/-- Two valid claims on one binding commitment hold of the same guard. -/
theorem Valid.both {Salt Id : Type} {commit : Shape → Array Int → Salt → Id} {i : Id}
    {P Q : Shape → Array Int → Prop} (hb : Binding commit) (hP : Valid commit i P)
    (hQ : Valid commit i Q) : ∃ s w, P s w ∧ Q s w := by
  obtain ⟨s, w, ρ, _, _, hs, hp⟩ := hP
  obtain ⟨s', w', ρ', _, _, hs', hq⟩ := hQ
  obtain ⟨rfl, rfl⟩ := hb s w ρ s' w' ρ' (hs.trans hs'.symm)
  exact ⟨s, w, hp, hq⟩

/-- A certificate and an accuracy claim on one commitment are about one guard: it is
robust on x and flags at most F of the prompts. -/
theorem Valid.certified_and_accurate {Salt Id : Type} {commit : Shape → Array Int → Salt → Id}
    {i : Id} (hb : Binding commit) {x : Bytes} {σ : List Nat} {r : Nat} {prompts : List Bytes}
    {F : Nat} (hc : Valid commit i fun s w => CertifiedClaim s w x σ r)
    (ha : Valid commit i fun s w => AccuracyClaim s w prompts F) :
    ∃ s w, Certified (modelOf s w) x σ r ∧ (prompts.filter (modelOf s w).flags).length ≤ F :=
  Valid.both hb hc ha

/-! ## Honest values fit the shape

With every weight below 2^weightBits in magnitude, as the circuits' range checks
enforce, the pre-activations stay below the bounds `Shape.convPre` and
`Shape.hiddenPre`. Those are the `C` of `Field.act_sound`, and `Shape.WellFormed`
gives the field room for them. -/

/-- Every weight is in (−2^weightBits, 2^weightBits). -/
def Shape.Bounded (s : Shape) (w : Array Int) : Prop :=
  ∀ v, v ∈ w → -(s.bound : Int) < v ∧ v < s.bound

theorem Shape.Bounded.getD {s : Shape} {w : Array Int} (h : s.Bounded w) (i : Nat) :
    -(s.bound : Int) < w.getD i 0 ∧ w.getD i 0 < s.bound := by
  have hb : (0 : Int) < s.bound := by
    have := Nat.two_pow_pos s.weightBits; unfold Shape.bound; omega
  unfold Array.getD
  split
  · exact h _ (Array.getElem_mem _)
  · omega

theorem sum_abs_le {f : Nat → Int} {B : Int} : ∀ {n : Nat}, (∀ i, i < n → -B ≤ f i ∧ f i ≤ B) →
    -(n * B) ≤ sum f n ∧ sum f n ≤ n * B
  | 0, _ => by simp
  | n + 1, h => by
    have ih := sum_abs_le (n := n) (fun i hi => h i (by omega))
    have hn := h n (by omega)
    rw [sum_succ, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- |conv_bias + Σ_{j<w} table| < (w + 1)·2^wb. -/
theorem windowPre_bound {s : Shape} {w : Array Int} (hw : s.Bounded w) (c : Nat) (x : Bytes) (i : Nat) :
    -(s.convPre : Int) < (modelOf s w).windowPre c x i ∧ (modelOf s w).windowPre c x i < s.convPre := by
  have hb := hw.getD (s.offsets.convBias + c)
  have hs := sum_abs_le (n := s.width) (B := s.bound - 1)
    (f := fun j => w.getD ((c * s.width + j) * 256 + byteAt x (i + j)) 0)
    fun j _ => by have := hw.getD ((c * s.width + j) * 256 + byteAt x (i + j)); omega
  have hc : (s.convPre : Int) = (s.width : Int) * s.bound + s.bound := by
    rw [Shape.convPre, Nat.add_mul, Nat.one_mul, Int.natCast_add, Int.natCast_mul]
  simp only [Model.windowPre, modelOf]
  rw [hc]
  rw [Int.mul_sub, Int.mul_one] at hs
  have : (0 : Int) ≤ s.width := Int.natCast_nonneg _
  omega

theorem mul_feature_bound {a p B : Int} (ha : -B < a ∧ a < B) (hp : 0 ≤ p ∧ p ≤ 255) :
    -((B - 1) * 255) ≤ a * p ∧ a * p ≤ (B - 1) * 255 := by
  have hB : 0 ≤ B - 1 := by omega
  constructor
  · have h1 : -(B - 1) * p ≤ a * p := Int.mul_le_mul_of_nonneg_right (by omega) hp.1
    have h2 : -(B - 1) * 255 ≤ -(B - 1) * p := by
      rw [Int.neg_mul, Int.neg_mul]; exact Int.neg_le_neg (Int.mul_le_mul_of_nonneg_left hp.2 hB)
    rw [Int.neg_mul] at h2; omega
  · have h1 : a * p ≤ (B - 1) * p := Int.mul_le_mul_of_nonneg_right (by omega) hp.1
    have h2 : (B - 1) * p ≤ (B - 1) * 255 := Int.mul_le_mul_of_nonneg_left hp.2 hB
    omega

/-- |b1 + Σ_c w1·p_c| < (1 + 255·C)·2^wb, for pooled features p_c in 0..=255. -/
theorem hiddenPre_bound {s : Shape} {w : Array Int} (hw : s.Bounded w) {p : Nat → Int}
    (hp : ∀ c, c < s.channels → 0 ≤ p c ∧ p c ≤ 255) (h : Nat) :
    -(s.hiddenPre : Int) < (modelOf s w).hiddenPre p h ∧ (modelOf s w).hiddenPre p h < s.hiddenPre := by
  have hb := hw.getD (s.offsets.b1 + h)
  have hs := sum_abs_le (n := s.channels) (B := (s.bound - 1) * 255)
    (f := fun c => w.getD (s.offsets.w1 + h * s.channels + c) 0 * p c)
    fun c hc => mul_feature_bound (hw.getD _) (hp c hc)
  have hc : (s.hiddenPre : Int) = s.bound + 255 * ((s.channels : Int) * s.bound) := by
    rw [Shape.hiddenPre, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Int.natCast_add, Int.natCast_mul]; rfl
  simp only [Model.hiddenPre, modelOf]
  rw [hc]
  have e : (s.channels : Int) * ((s.bound - 1) * 255) = 255 * ((s.channels : Int) * s.bound) - 255 * s.channels := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_comm (s.bound : Int) 255, ← Int.mul_assoc,
      Int.mul_comm (s.channels : Int) 255, Int.mul_assoc]
  rw [e] at hs
  have : (0 : Int) ≤ s.channels := Int.natCast_nonneg _
  omega

/-! ## Gadgets on a committed guard -/

open Field in
/-- The `act` gadget on a window pre-activation of a well-formed, bounded guard computes
`windowAct`: if its constraints hold, with `v` the field value of the pre-activation and
the bit widths Rust gives it, its output is the model's activation. -/
theorem conv_act_sound {s : Shape} {w : Array Int} (hs : s.WellFormed) (hw : s.Bounded w)
    {c i : Nat} {x : Bytes} {v q n a t e : Int} {r low low' : List Int}
    (hv : Cong v ((modelOf s w).windowPre c x i))
    (hrlen : r.length = s.convShift) (hlowlen : low.length = max s.convQBits 10 - 1)
    (hr : Boolean r) (hcon : Cong (q * 2 ^ r.length + bitsVal r) v)
    (hlow : Boolean (low ++ [n])) (hq : Cong (bitsVal (low ++ [n])) (q + 2 ^ low.length))
    (ha : Cong a (n * q))
    (hlow' : Boolean (low' ++ [t])) (hlen : low'.length = low.length)
    (ht : Cong (bitsVal (low' ++ [t])) (a - 255 + 2 ^ low'.length))
    (he : Cong e (t * a)) :
    Cong (a - e + 255 * t) ((modelOf s w).windowAct c x i) := by
  have ⟨lo, hi⟩ := windowPre_bound hw c x i
  have ⟨room, room₂, h9⟩ := hs.conv_room
  rw [← hrlen] at room
  rw [← hlowlen] at room room₂ h9
  have := act_sound hv lo hi hr hcon hlow hq ha hlow' hlen ht he room room₂ h9
  rw [hrlen] at this
  exact this

end Redline
