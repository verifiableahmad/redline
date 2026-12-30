import Redline.Model

/-!
# Soundness of the circuit gadgets

`crates/redline-circuit/src/gadgets.rs` builds the guard's integer operations out of
constraints over F_p, where p = 2^64 − 2^32 + 1. A constraint is an equation in the
field, so between integers it only says the two sides are congruent mod p. Each
theorem here says: if a gadget's constraints hold, and the values it is given stay in
stated bounds, then its output is the integer operation `Redline.Model` uses. Field
arithmetic and integer arithmetic agree.

The method is the same throughout. A range check is a bit decomposition, so it gives a
field value an integer representative in a known range. Two congruent integers less
than p apart are equal (`Cong.eq`). The bounds that make "less than p apart" true are
the `room` hypotheses, and `Redline.Shape` derives them from a well-formed shape.

Values are integers standing for field elements, and `Cong a b` is a ≡ b (mod p). Each
theorem names the Rust gadget it covers, and takes the constraints that gadget emits as
hypotheses, in the order it emits them.
-/

namespace Redline.Field

/-- The Goldilocks prime, the field of the proof system (`redline-crypto/src/field.rs`). -/
def P : Int := 18446744069414584321

/-- `a = b` in F_p. -/
def Cong (a b : Int) : Prop := ∃ k : Int, a = b + P * k

/-- `omega`, with `P` unfolded to its value. -/
macro "p_omega" : tactic => `(tactic| ((try simp only [P] at *); omega))

namespace Cong

theorem refl (a : Int) : Cong a a := ⟨0, by p_omega⟩

theorem of_eq {a b : Int} (h : a = b) : Cong a b := h ▸ refl a

theorem symm {a b : Int} (h : Cong a b) : Cong b a := by
  obtain ⟨k, h⟩ := h; exact ⟨-k, by p_omega⟩

theorem trans {a b c : Int} (h₁ : Cong a b) (h₂ : Cong b c) : Cong a c := by
  obtain ⟨k₁, h₁⟩ := h₁; obtain ⟨k₂, h₂⟩ := h₂; exact ⟨k₁ + k₂, by p_omega⟩

theorem add {a b c d : Int} (h₁ : Cong a b) (h₂ : Cong c d) : Cong (a + c) (b + d) := by
  obtain ⟨k₁, h₁⟩ := h₁; obtain ⟨k₂, h₂⟩ := h₂; exact ⟨k₁ + k₂, by p_omega⟩

theorem sub {a b c d : Int} (h₁ : Cong a b) (h₂ : Cong c d) : Cong (a - c) (b - d) := by
  obtain ⟨k₁, h₁⟩ := h₁; obtain ⟨k₂, h₂⟩ := h₂; exact ⟨k₁ - k₂, by p_omega⟩

theorem mul_right {a b : Int} (c : Int) (h : Cong a b) : Cong (a * c) (b * c) := by
  obtain ⟨k, h⟩ := h; exact ⟨k * c, by rw [h, Int.add_mul, Int.mul_assoc]⟩

/-- Congruent integers less than p apart are equal. -/
theorem eq {a b : Int} (h : Cong a b) (h₁ : a - b < P) (h₂ : -P < a - b) : a = b := by
  obtain ⟨k, h⟩ := h; p_omega

end Cong

/-- A boolean's product with anything is that thing or zero, so gates on a bit are
congruences we can read off. -/
theorem cong_bit_mul {bit x X : Int} (hbit : bit = 0 ∨ bit = 1) (hx : Cong x X) :
    Cong (bit * x) (bit * X) := by
  rcases hbit with rfl | rfl
  · simp only [Int.zero_mul]; exact Cong.refl 0
  · simp only [Int.one_mul]; exact hx

/-! ## Bits -/

/-- `Σ b_i · 2^i`, least significant first: how `alloc_bits` recomposes its bits. -/
def bitsVal : List Int → Int
  | [] => 0
  | b :: bs => b + 2 * bitsVal bs

/-- Every entry is a bit. The proof system checks b² = b for every `Bit` variable. -/
def Boolean (bs : List Int) : Prop := ∀ b, b ∈ bs → b = 0 ∨ b = 1

theorem Boolean.tail {b : Int} {bs : List Int} (h : Boolean (b :: bs)) : Boolean bs :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Boolean.left {bs cs : List Int} (h : Boolean (bs ++ cs)) : Boolean bs :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem Boolean.last {bs : List Int} {s : Int} (h : Boolean (bs ++ [s])) : s = 0 ∨ s = 1 :=
  h s (List.mem_append_right _ (List.mem_singleton_self _))

theorem two_pow_succ (n : Nat) : (2 : Int) ^ (n + 1) = 2 * 2 ^ n := by
  rw [Int.pow_succ, Int.mul_comm]

theorem bitsVal_range : ∀ bs : List Int, Boolean bs → 0 ≤ bitsVal bs ∧ bitsVal bs < 2 ^ bs.length
  | [], _ => by simp [bitsVal]
  | b :: bs, h => by
    have hb := h b (List.mem_cons_self ..)
    have ih := bitsVal_range bs h.tail
    have := two_pow_succ bs.length
    simp only [bitsVal, List.length_cons]
    omega

/-- The top bit of a decomposition, split off. -/
theorem bitsVal_append_bit : ∀ (bs : List Int) (s : Int),
    bitsVal (bs ++ [s]) = bitsVal bs + 2 ^ bs.length * s
  | [], s => by simp [bitsVal]
  | b :: bs, s => by
    have ih := bitsVal_append_bit bs s
    simp only [List.cons_append, bitsVal, List.length_cons, ih, two_pow_succ, Int.mul_add,
      Int.mul_assoc]
    omega

/-- `bits(x, n)`: n bits whose recomposition is x. Then x stands for an integer in
`[0, 2^n)`. -/
theorem bits_sound {x : Int} {bs : List Int} (h : Boolean bs) (c : Cong (bitsVal bs) x) :
    ∃ X, Cong x X ∧ 0 ≤ X ∧ X < 2 ^ bs.length :=
  ⟨bitsVal bs, c.symm, bitsVal_range bs h⟩

/-- `signed_range(x, n)`: the n bits of x + 2^(n−1), whose top bit `s` it returns.
Then x stands for an integer in `[−2^(n−1), 2^(n−1))`, and `s` is its sign. `low` is
the other n − 1 bits. -/
theorem signed_range_sound {x s : Int} {low : List Int} (h : Boolean (low ++ [s]))
    (c : Cong (bitsVal (low ++ [s])) (x + 2 ^ low.length)) :
    ∃ X, Cong x X ∧ -(2 ^ low.length) ≤ X ∧ X < 2 ^ low.length ∧ (s = 1 ↔ 0 ≤ X) := by
  rw [bitsVal_append_bit] at c
  have ⟨h0, h1⟩ := bitsVal_range low h.left
  refine ⟨bitsVal low + 2 ^ low.length * s - 2 ^ low.length, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := c; exact ⟨-k, by p_omega⟩
  · rcases h.last with rfl | rfl <;> simp only [Int.mul_zero, Int.mul_one, Int.add_zero] <;>
      exact ⟨by omega, by omega, fun _ => by first | trivial | omega,
        fun _ => by first | trivial | omega⟩

/-- `range(x, 0, d)` when d isn't a power of two: the bits of x and of d − 1 − x, the
same number of each, with 2^n ≥ d − 1. Then x stands for an integer in `[0, d)`. -/
theorem range_sound {x d : Int} {b₁ b₂ : List Int} (h₁ : Boolean b₁) (h₂ : Boolean b₂)
    (hlen : b₂.length = b₁.length) (c₁ : Cong (bitsVal b₁) x) (c₂ : Cong (bitsVal b₂) (d - 1 - x))
    (hd : 0 < d) (room : 2 * 2 ^ b₁.length + d ≤ P) :
    ∃ R, Cong x R ∧ 0 ≤ R ∧ R < d := by
  have ⟨r0, r1⟩ := bitsVal_range b₁ h₁
  have ⟨s0, s1⟩ := bitsVal_range b₂ h₂
  rw [hlen] at s1
  -- d − 1 − R₁ ≡ R₂, and the two are less than p apart.
  have c : Cong (bitsVal b₂) (d - 1 - bitsVal b₁) := c₂.trans (Cong.sub (Cong.refl _) c₁.symm)
  have e := c.eq (by p_omega) (by p_omega)
  exact ⟨bitsVal b₁, c₁.symm, r0, by omega⟩

/-- `range(x, 0, d)` when d = 2^n: one decomposition is enough. -/
theorem range_pow_two_sound {x : Int} {b : List Int} (h : Boolean b) (c : Cong (bitsVal b) x) :
    ∃ R, Cong x R ∧ 0 ≤ R ∧ R < 2 ^ b.length :=
  bits_sound h c

/-! ## Floors -/

/-- `floor_shift(v, s, qbits)`: a witness q and s remainder bits r with q·2^s + r = v,
and `signed_range(q, qbits)`, whose sign bit `sgn` it returns (`low` is its other
qbits − 1 bits). Say v stands for the integer V, with |V| < C, and the field has room:
2^(qbits−1)·2^s + 2^s + C ≤ p. Then q is ⌊V / 2^s⌋, the bit is its sign, and it lies in
the signed range. Without the range check on q, or with r one bit short, a prover could
pick another quotient: the lying-prover tests in gadgets.rs do exactly that. -/
theorem floor_shift_sound {v V q sgn C : Int} {r low : List Int}
    (hV : Cong v V) (hVlo : -C < V) (hVhi : V < C)
    (hr : Boolean r) (hcon : Cong (q * 2 ^ r.length + bitsVal r) v)
    (hlow : Boolean (low ++ [sgn])) (hq : Cong (bitsVal (low ++ [sgn])) (q + 2 ^ low.length))
    (room : 2 ^ low.length * 2 ^ r.length + 2 ^ r.length + C ≤ P) :
    Cong q (V / 2 ^ r.length) ∧ (sgn = 1 ↔ 0 ≤ V / 2 ^ r.length) ∧
      -(2 ^ low.length) ≤ V / 2 ^ r.length ∧ V / 2 ^ r.length < 2 ^ low.length := by
  obtain ⟨Q, hqQ, hQlo, hQhi, hsQ⟩ := signed_range_sound hlow hq
  have ⟨r0, r1⟩ := bitsVal_range r hr
  have hD : (0 : Int) < 2 ^ r.length := Int.pow_pos (by decide)
  have c : Cong (Q * 2 ^ r.length + bitsVal r) V :=
    (Cong.add (Cong.mul_right _ hqQ.symm) (Cong.refl _)).trans (hcon.trans hV)
  have lo := Int.mul_le_mul_of_nonneg_right hQlo (Int.le_of_lt hD)
  have hi := Int.mul_lt_mul_of_pos_right hQhi hD
  rw [Int.neg_mul] at lo
  have e := c.eq (by p_omega) (by p_omega)
  have hdiv : V / 2 ^ r.length = Q :=
    ((Int.ediv_emod_unique hD).mpr ⟨by rw [Int.mul_comm]; omega, r0, r1⟩).1
  rw [hdiv]
  exact ⟨hqQ, hsQ, hQlo, hQhi⟩

/-- `act(v, s, qbits)`, the model's `act`: `floor_shift(v, s, qbits)` gives q and
n = [q ≥ 0]; the gate a = n·q is max(q, 0); `signed_range(a − 255, qbits)` gives
t = [a ≥ 255]; the gate e = t·a; the output is a − e + 255·t. Rust passes
qbits = max(qbits, 10), so 2^(qbits−1) ≥ 512 > 255 (`h9`). -/
theorem act_sound {v V q n a t e C : Int} {r low low' : List Int}
    (hV : Cong v V) (hVlo : -C < V) (hVhi : V < C)
    (hr : Boolean r) (hcon : Cong (q * 2 ^ r.length + bitsVal r) v)
    (hlow : Boolean (low ++ [n])) (hq : Cong (bitsVal (low ++ [n])) (q + 2 ^ low.length))
    (ha : Cong a (n * q))
    (hlow' : Boolean (low' ++ [t])) (hlen : low'.length = low.length)
    (ht : Cong (bitsVal (low' ++ [t])) (a - 255 + 2 ^ low'.length))
    (he : Cong e (t * a))
    (room : 2 ^ low.length * 2 ^ r.length + 2 ^ r.length + C ≤ P)
    (room₂ : 2 * 2 ^ low.length ≤ P) (h9 : 9 ≤ low.length) :
    Cong (a - e + 255 * t) (act V r.length) := by
  obtain ⟨hqQ, hnQ, hQlo, hQhi⟩ := floor_shift_sound hV hVlo hVhi hr hcon hlow hq room
  obtain ⟨A, haA, hAlo, hAhi, htA⟩ := signed_range_sound hlow' ht
  rw [hlen] at hAlo hAhi
  have h512 : (512 : Int) ≤ 2 ^ low.length := by
    have := Int.ofNat_le.mpr (Nat.pow_le_pow_right (n := 2) (by decide) h9)
    rw [Int.natCast_pow, Int.natCast_pow] at this
    exact this
  have hact : act V r.length = min (max (V / 2 ^ r.length) 0) 255 := by
    have : ((2 ^ r.length : Nat) : Int) = (2 : Int) ^ r.length := by push_cast; rfl
    unfold act; rw [this]
  rw [hact]
  generalize V / 2 ^ r.length = Q at *
  -- a ≡ max(Q, 0)
  have hM : Cong a (if 0 ≤ Q then Q else 0) := by
    refine ha.trans ?_
    rcases hlow.last with rfl | rfl
    · simp only [Int.zero_mul]; exact Cong.of_eq (by split <;> omega)
    · simp only [Int.one_mul]; exact hqQ.trans (Cong.of_eq (by split <;> omega))
  generalize hMdef : (if 0 ≤ Q then Q else 0) = M at hM
  have hM0 : 0 ≤ M ∧ M < 2 ^ low.length ∧ M = max Q 0 := by
    subst hMdef; split <;> omega
  -- A = M − 255: both stand for a − 255 and are less than p apart.
  have hA : A = M - 255 := (Cong.sub hM (Cong.refl 255) |>.symm.trans haA).symm.eq
    (by p_omega) (by p_omega)
  have heM : Cong e (t * M) := he.trans (cong_bit_mul hlow'.last hM)
  refine (Cong.add (Cong.sub hM heM) (Cong.refl _)).trans (Cong.of_eq ?_)
  rcases hlow'.last with rfl | rfl
  · have : ¬ 0 ≤ A := fun h => absurd (htA.mpr h) (by decide)
    omega
  · have : 0 ≤ A := htA.mp rfl
    omega

/-- `floor_div(v, d, qbits)`: witnesses q and r, `range(r, 0, d)` (which gives r a
representative R in `[0, d)`, by `range_sound`), `bits(q, qbits)`, and q·d + r = v.
With v standing for V, |V| < C, and room 2^qbits·d + C ≤ p, q is ⌊V / d⌋, and V ≥ 0. -/
theorem floor_div_sound {v V q r R d C : Int} {qb : List Int}
    (hV : Cong v V) (hVlo : -C < V) (hVhi : V < C) (hd : 0 < d)
    (hR : Cong r R) (hR0 : 0 ≤ R) (hRd : R < d)
    (hqb : Boolean qb) (hq : Cong (bitsVal qb) q)
    (hcon : Cong (q * d + r) v)
    (room : 2 ^ qb.length * d + C ≤ P) :
    Cong q (V / d) ∧ 0 ≤ V := by
  obtain ⟨Q, hqQ, hQ0, hQhi⟩ := bits_sound hqb hq
  have c : Cong (Q * d + R) V := (Cong.add (Cong.mul_right _ hqQ.symm) hR.symm).trans (hcon.trans hV)
  have lo := Int.mul_nonneg hQ0 (Int.le_of_lt hd)
  have hi := Int.mul_le_mul_of_nonneg_right (Int.le_sub_one_of_lt hQhi) (Int.le_of_lt hd)
  rw [Int.sub_mul, Int.one_mul] at hi
  have e := c.eq (by p_omega) (by p_omega)
  have hdiv : V / d = Q := ((Int.ediv_emod_unique hd).mpr ⟨by rw [Int.mul_comm]; omega, hR0, hRd⟩).1
  exact ⟨hdiv ▸ hqQ, by omega⟩

/-- `select(bit, a, b)`: d = a − b, the gate c = bit·d, and the output b + c. -/
theorem select_sound {bit a b dd c : Int} (hbit : bit = 0 ∨ bit = 1) (hd : Cong dd (a - b))
    (hc : Cong c (bit * dd)) : Cong (b + c) (if bit = 1 then a else b) := by
  have key : (if bit = 1 then a else b) = b + bit * (a - b) := by
    rcases hbit with rfl | rfl <;> simp <;> omega
  rw [key]
  exact Cong.add (Cong.refl b) (hc.trans (cong_bit_mul hbit hd))

end Redline.Field
