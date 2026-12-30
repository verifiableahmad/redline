import Redline.Gadgets

/-!
# Shapes, and why the field has room

`Shape` mirrors `crates/redline-circuit/src/shape.rs`: the public part of a committed
guard. The verifier builds the circuit from the shape alone, so every range check's
width comes from here (`convQBits`, `hiddenQBits`, `logitBits`).

`WellFormed` is `Shape::validate`, check for check. Under it, the room hypotheses of
`Redline.Field` hold for every gadget the circuits use:

- `act_room`: `act` on a window or hidden pre-activation (`floor_shift` plus the clamp);
- `pool_room`: `floor_div` by the window count, and the range check on its remainder.

So in a well-formed shape, a satisfied gadget computes the integer operation. A shape
outside these limits is rejected by the verifier before it builds anything: that's what
made the hostile shape of review finding F3 (`weight_bits 52`) harmless.
-/

namespace Redline

open Field

/-- Bits of `m`: the least b with m < 2^b. -/
def bitLength (m : Nat) : Nat := if m = 0 then 0 else m.log2 + 1

/-- `signed_bits` (gadgets.rs): |x| ≤ m implies |x| < 2^(signedBits m − 1). -/
def signedBits (m : Nat) : Nat := bitLength m + 1

theorem lt_two_pow_bitLength (m : Nat) : m < 2 ^ bitLength m := by
  unfold bitLength
  split
  · simp_all
  · exact Nat.lt_log2_self

theorem two_pow_bitLength_le {m : Nat} (h : 0 < m) : 2 ^ bitLength m ≤ 2 * m := by
  unfold bitLength
  rw [ite_eq_right (by omega), Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))

structure Shape where
  width : Nat
  channels : Nat
  hidden : Nat
  maxLen : Nat
  convShift : Nat
  shift1 : Nat
  /-- Every weight satisfies |w| < 2^weightBits. -/
  weightBits : Nat
  deriving Repr, DecidableEq

namespace Shape
variable (s : Shape)

/-- `num_weights`: table, conv_bias, w1, b1, w2, b2. -/
def numWeights : Nat :=
  s.channels * s.width * 256 + s.channels + s.hidden * s.channels + s.hidden + s.hidden + 1

def bound : Nat := 2 ^ s.weightBits

/-- |conv_bias + Σ_{j<w} table| < (w + 1)·2^wb. -/
def convPre : Nat := (s.width + 1) * s.bound

/-- |b1 + Σ_c w1·p_c| < (1 + 255·C)·2^wb, for pooled features in 0..=255. -/
def hiddenPre : Nat := (1 + 255 * s.channels) * s.bound

/-- `conv_q_bits`. -/
def convQBits : Nat := signedBits (s.convPre / 2 ^ s.convShift + 1)

/-- `hidden_q_bits`. -/
def hiddenQBits : Nat := signedBits (s.hiddenPre / 2 ^ s.shift1 + 1)

/-- `logit_bits`: |z| < (1 + 255·H)·2^wb. -/
def logitBits : Nat := signedBits ((1 + 255 * s.hidden) * s.bound)

/-- `Shape::validate`, with `MAX_WIDTH = 16`, `MAX_DIM = 1024`, `MAX_LEN = 2^16`,
`MAX_SHIFT = 32`, `MAX_WEIGHT_BITS = 21` and `MAX_RANGE_BITS = 48`. -/
structure WellFormed : Prop where
  width : 1 ≤ s.width ∧ s.width ≤ 16
  channels : 1 ≤ s.channels ∧ s.channels ≤ 1024
  hidden : 1 ≤ s.hidden ∧ s.hidden ≤ 1024
  maxLen : s.width ≤ s.maxLen ∧ s.maxLen ≤ 2 ^ 16
  convShift : s.convShift ≤ 32
  shift1 : s.shift1 ≤ 32
  weightBits : s.weightBits ≤ 21
  convQ : 1 ≤ s.convQBits ∧ s.convQBits ≤ 48
  hiddenQ : 1 ≤ s.hiddenQBits ∧ s.hiddenQBits ≤ 48
  logit : 1 ≤ s.logitBits ∧ s.logitBits ≤ 48

instance : Decidable s.WellFormed :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩,
     fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩

variable {s}

theorem WellFormed.bound_le (h : s.WellFormed) : s.bound ≤ 2 ^ 21 :=
  Nat.pow_le_pow_right (by decide) h.weightBits

theorem WellFormed.convPre_le (h : s.WellFormed) : s.convPre ≤ 2 ^ 39 := by
  have := Nat.mul_le_mul (Nat.add_le_add_right h.width.2 1) h.bound_le
  unfold convPre; omega

theorem WellFormed.hiddenPre_le (h : s.WellFormed) : s.hiddenPre ≤ 2 ^ 39 := by
  have := Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 255 h.channels.2) 1) h.bound_le
  unfold hiddenPre; omega

end Shape

/-- The room `act_sound` needs, for a pre-activation bounded by C and a shift sh, at the
width Rust gives it: `act` widens qbits to at least 10. In `act_sound`, `low` has
qbits − 1 bits and `r` has sh. -/
theorem act_room {C sh : Nat} (hC : C ≤ 2 ^ 39) (hsh : sh ≤ 32) :
    let qb := max (signedBits (C / 2 ^ sh + 1)) 10
    (2 : Int) ^ (qb - 1) * 2 ^ sh + 2 ^ sh + C ≤ P ∧ 2 * (2 : Int) ^ (qb - 1) ≤ P ∧
      9 ≤ qb - 1 := by
  intro qb
  have hY : 2 ^ sh ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hsh
  have hYpos : 0 < 2 ^ sh := Nat.two_pow_pos sh
  -- 2^(qb−1) is at most 512 or 2·(C / 2^sh + 1).
  have hX : 2 ^ (qb - 1) ≤ 2 * (C / 2 ^ sh + 1) + 512 := by
    have h1 := two_pow_bitLength_le (m := C / 2 ^ sh + 1) (Nat.zero_lt_succ _)
    have h2 : qb - 1 = max (bitLength (C / 2 ^ sh + 1)) 9 := by
      simp only [qb, signedBits]; omega
    rw [h2]
    rcases Nat.le_total (bitLength (C / 2 ^ sh + 1)) 9 with h | h
    · rw [Nat.max_eq_right h]
      have := Nat.pow_le_pow_right (n := 2) (by decide) h
      omega
    · rw [Nat.max_eq_left h]; omega
  have hdiv := Nat.div_mul_le_self C (2 ^ sh)
  have hcast : ((2 ^ (qb - 1) * 2 ^ sh + 2 ^ sh + C : Nat) : Int) =
      (2 : Int) ^ (qb - 1) * 2 ^ sh + 2 ^ sh + C := by push_cast; rfl
  have hcast2 : ((2 * 2 ^ (qb - 1) : Nat) : Int) = 2 * (2 : Int) ^ (qb - 1) := by push_cast; rfl
  refine ⟨?_, ?_, by simp only [qb]; omega⟩
  · rw [← hcast]; simp only [P]
    generalize 2 ^ (qb - 1) = X at *
    generalize C / 2 ^ sh = D at *
    generalize 2 ^ sh = Y at *
    have hXY : X * Y ≤ 2 * (D * Y) + 514 * Y := by
      have := Nat.mul_le_mul_right Y hX
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_one] at this
      omega
    omega
  · rw [← hcast2]; simp only [P]
    have : C / 2 ^ sh ≤ C := Nat.div_le_self C _
    generalize C / 2 ^ sh = D at *
    omega

/-- The room `floor_div_sound` and `range_sound` need when pooling: the window count d
is at most `max_len`, the sum is at most 255·d, the quotient has 8 bits, and the
remainder's range check uses `bitLength (d − 1)` bits. -/
theorem pool_room {d : Nat} (hd : d ≤ 2 ^ 16) :
    (2 : Int) ^ 8 * d + (255 * d + 1) ≤ P ∧ 2 * (2 : Int) ^ bitLength (d - 1) + d ≤ P := by
  have h := lt_two_pow_bitLength (d - 1)
  have h2 : bitLength (d - 1) ≤ 16 := by
    unfold bitLength; split
    · omega
    · have := (Nat.log2_lt (n := d - 1) (k := 16) (by omega)).mpr (by omega); omega
  have h3 : 2 ^ bitLength (d - 1) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) h2
  have hcast : ((2 ^ bitLength (d - 1) : Nat) : Int) = (2 : Int) ^ bitLength (d - 1) := by push_cast; rfl
  rw [← hcast]; simp only [P]
  omega

namespace Shape.WellFormed
variable {s : Shape} (h : s.WellFormed)
include h

/-- The room for `act` on a window pre-activation, at `max(conv_q_bits, 10)`. -/
theorem conv_room :
    (2 : Int) ^ (max s.convQBits 10 - 1) * 2 ^ s.convShift + 2 ^ s.convShift + s.convPre ≤ P ∧
      2 * (2 : Int) ^ (max s.convQBits 10 - 1) ≤ P ∧ 9 ≤ max s.convQBits 10 - 1 :=
  act_room h.convPre_le h.convShift

/-- The room for `act` on a hidden pre-activation, at `max(hidden_q_bits, 10)`. -/
theorem hidden_room :
    (2 : Int) ^ (max s.hiddenQBits 10 - 1) * 2 ^ s.shift1 + 2 ^ s.shift1 + s.hiddenPre ≤ P ∧
      2 * (2 : Int) ^ (max s.hiddenQBits 10 - 1) ≤ P ∧ 9 ≤ max s.hiddenQBits 10 - 1 :=
  act_room h.hiddenPre_le h.shift1

/-- The room for pooling over at most `max_len` windows. -/
theorem pool_room {d : Nat} (hd : d ≤ s.maxLen) :
    (2 : Int) ^ 8 * d + (255 * d + 1) ≤ P ∧ 2 * (2 : Int) ^ bitLength (d - 1) + d ≤ P :=
  Redline.pool_room (Nat.le_trans hd h.maxLen.2)

end Shape.WellFormed

end Redline
