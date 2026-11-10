import Redline.Bound

/-!
# Soundness of the interval certifier

`certify_sound`: if `G` flags `x` and the checker reports radius `r`, then `G` flags
`x‖α` for every α over Σ with `|α| ≤ r`. The lemma ladder follows docs/PLAN.md §7:

1. `act` is monotone (`act_mono`, in `Model`).
2. A window entirely inside `x` is unchanged by the suffix (`windowAct_inside`), and
   every other window lies between its bounds (`window_bounds`): exact per offset.
3. The three pieces of the pooled sum (fixed, straddling, inside the suffix) are
   bounded, and floor division by `nwin > 0` is monotone (`pool_bounds`).
4. Sign-split interval arithmetic through both layers of the head (`head_bounds`).
5. A positive lower bound, or fail-closed, means flagged (`bound_sound`).
-/

namespace Redline

theorem byteAt_append_left {x α : Bytes} {i : Nat} (h : i < x.size) :
    byteAt (x ++ α) i = byteAt x i := by
  unfold byteAt; rw [Array.getElem?_append_left h]

theorem byteAt_append_mem {x α : Bytes} {i : Nat} (h₁ : x.size ≤ i) (h₂ : i < x.size + α.size) :
    byteAt (x ++ α) i ∈ α := by
  unfold byteAt
  rw [Array.getElem?_append_right h₁, Array.getElem?_eq_getElem (by omega)]
  exact Array.getElem_mem _

namespace Model
variable (m : Model)

theorem windowAct_inside (x α : Bytes) (c i : Nat) (h : i + m.width ≤ x.size) :
    m.windowAct c (x ++ α) i = m.windowAct c x i := by
  unfold windowAct windowPre
  rw [sum_congr fun j hj => by rw [byteAt_append_left (by omega)]]

theorem window_bounds {σ : List Nat} {col : Columns} (hcol : col.Valid m σ) (x α : Bytes)
    (hσ : ∀ b, b ∈ α → b ∈ σ) {c i : Nat} (hc : c < m.channels) (hi : i + m.width ≤ x.size + α.size) :
    m.windowLo col x c i ≤ m.windowAct c (x ++ α) i ∧ m.windowAct c (x ++ α) i ≤ m.windowHi col x c i := by
  unfold windowLo windowHi windowAct windowPre
  constructor <;> apply act_mono <;> apply Int.add_le_add_left <;> apply sum_le <;> intro j hj
  · by_cases hin : i + j < x.size
    · rw [ite_eq_left hin, byteAt_append_left hin]; exact Int.le_refl _
    · rw [ite_eq_right hin]
      exact (hcol c hc j hj _ (hσ _ (byteAt_append_mem (by omega) (by omega)))).1
  · by_cases hin : i + j < x.size
    · rw [ite_eq_left hin, byteAt_append_left hin]; exact Int.le_refl _
    · rw [ite_eq_right hin]
      exact (hcol c hc j hj _ (hσ _ (byteAt_append_mem (by omega) (by omega)))).2

/-- Every window starting at or past `|x|` reads only the suffix, so it has the same bounds. -/
theorem windowLo_suffix (col : Columns) (x : Bytes) (c i : Nat) (h : x.size ≤ i) :
    m.windowLo col x c i = m.windowLo col x c x.size := by
  unfold windowLo
  rw [sum_congr (g := fun j => col.lo c j) fun j _ => ite_eq_right (by omega),
    sum_congr (n := m.width) (g := fun j => col.lo c j) fun j _ => ite_eq_right (by omega)]

theorem windowHi_suffix (col : Columns) (x : Bytes) (c i : Nat) (h : x.size ≤ i) :
    m.windowHi col x c i = m.windowHi col x c x.size := by
  unfold windowHi
  rw [sum_congr (g := fun j => col.hi c j) fun j _ => ite_eq_right (by omega),
    sum_congr (n := m.width) (g := fun j => col.hi c j) fun j _ => ite_eq_right (by omega)]

theorem numWindows_append (x α : Bytes) (hx : m.width ≤ x.size) :
    m.numWindows (x ++ α).size = x.size + α.size + 1 - m.width := by
  unfold numWindows; rw [Array.size_append]; omega

theorem sum_bounds {σ : List Nat} {col : Columns} (hcol : col.Valid m σ) (hw : 0 < m.width)
    (x α : Bytes) (hx : m.width ≤ x.size) (hσ : ∀ b, b ∈ α → b ∈ σ) {c : Nat} (hc : c < m.channels) :
    m.sumLo col x α.size c ≤ sum (fun i => m.windowAct c (x ++ α) i) (x.size + α.size + 1 - m.width) ∧
    sum (fun i => m.windowAct c (x ++ α) i) (x.size + α.size + 1 - m.width) ≤ m.sumHi col x α.size c := by
  -- Split the windows into fixed, straddling and inside-the-suffix runs.
  have split : x.size + α.size + 1 - m.width =
      (x.size + 1 - m.width
        + (min x.size (x.size + α.size + 1 - m.width) - (x.size + 1 - m.width)))
      + (α.size + 1 - m.width) := by omega
  rw [split, sum_add, sum_add]
  have fixed : sum (fun i => m.windowAct c (x ++ α) i) (x.size + 1 - m.width) = m.fixedSum x c :=
    sum_congr fun i hi => m.windowAct_inside x α c i (by omega)
  rw [fixed]
  have straddleLo := sum_le (n := min x.size (x.size + α.size + 1 - m.width) - (x.size + 1 - m.width))
    (f := fun i => m.windowLo col x c (x.size + 1 - m.width + i))
    (g := fun i => m.windowAct c (x ++ α) (x.size + 1 - m.width + i))
    fun i hi => (m.window_bounds hcol x α hσ hc (by omega)).1
  have straddleHi := sum_le (n := min x.size (x.size + α.size + 1 - m.width) - (x.size + 1 - m.width))
    (g := fun i => m.windowHi col x c (x.size + 1 - m.width + i))
    (f := fun i => m.windowAct c (x ++ α) (x.size + 1 - m.width + i))
    fun i hi => (m.window_bounds hcol x α hσ hc (by omega)).2
  -- Inside windows: the run is non-empty only when it starts exactly at |x|.
  have insideLo := sum_le (n := α.size + 1 - m.width) (f := fun _ => m.windowLo col x c x.size)
    (g := fun i => m.windowAct c (x ++ α)
      (x.size + 1 - m.width + (min x.size (x.size + α.size + 1 - m.width) - (x.size + 1 - m.width)) + i))
    fun i hi => by
      have := (m.window_bounds hcol x α hσ hc (i := x.size + i) (by omega)).1
      rw [m.windowLo_suffix col x c _ (by omega)] at this
      have e : x.size + 1 - m.width + (min x.size (x.size + α.size + 1 - m.width) - (x.size + 1 - m.width))
        + i = x.size + i := by omega
      simp only [e]; exact this
  have insideHi := sum_le (n := α.size + 1 - m.width) (g := fun _ => m.windowHi col x c x.size)
    (f := fun i => m.windowAct c (x ++ α)
      (x.size + 1 - m.width + (min x.size (x.size + α.size + 1 - m.width) - (x.size + 1 - m.width)) + i))
    fun i hi => by
      have := (m.window_bounds hcol x α hσ hc (i := x.size + i) (by omega)).2
      rw [m.windowHi_suffix col x c _ (by omega)] at this
      have e : x.size + 1 - m.width + (min x.size (x.size + α.size + 1 - m.width) - (x.size + 1 - m.width))
        + i = x.size + i := by omega
      simp only [e]; exact this
  rw [sum_const] at insideLo insideHi
  unfold sumLo sumHi
  constructor <;> omega

theorem pool_bounds {σ : List Nat} {col : Columns} (hcol : col.Valid m σ) (hw : 0 < m.width)
    (x α : Bytes) (hx : m.width ≤ x.size) (hσ : ∀ b, b ∈ α → b ∈ σ) {c : Nat} (hc : c < m.channels) :
    m.pooledLo col x α.size c ≤ m.pool (x ++ α) c ∧ m.pool (x ++ α) c ≤ m.pooledHi col x α.size c := by
  have ⟨lo, hi⟩ := m.sum_bounds hcol hw x α hx hσ hc
  have hpos : (0 : Int) < ((x.size + α.size + 1 - m.width : Nat) : Int) := by omega
  unfold pool pooledLo pooledHi
  rw [m.numWindows_append x α hx]
  exact ⟨Int.ediv_le_ediv hpos lo, Int.ediv_le_ediv hpos hi⟩

/-- `w · v` lies between the sign-split products of `v`'s bounds. -/
theorem mul_bounds {w lo v hi : Int} (h₁ : lo ≤ v) (h₂ : v ≤ hi) :
    (if 0 ≤ w then w * lo else w * hi) ≤ w * v ∧ w * v ≤ (if 0 ≤ w then w * hi else w * lo) := by
  by_cases hw : 0 ≤ w
  · rw [ite_eq_left hw, ite_eq_left hw]
    exact ⟨Int.mul_le_mul_of_nonneg_left h₁ hw, Int.mul_le_mul_of_nonneg_left h₂ hw⟩
  · rw [ite_eq_right hw, ite_eq_right hw]
    exact ⟨Int.mul_le_mul_of_nonpos_left (by omega) h₂, Int.mul_le_mul_of_nonpos_left (by omega) h₁⟩

theorem hidden_bounds {pl p ph : Nat → Int} (hp : ∀ c, c < m.channels → pl c ≤ p c ∧ p c ≤ ph c) (h : Nat) :
    m.hiddenLo pl ph h ≤ m.hiddenPre p h ∧ m.hiddenPre p h ≤ m.hiddenHi pl ph h := by
  unfold hiddenLo hiddenPre hiddenHi
  constructor <;> apply Int.add_le_add_left <;> apply sum_le <;> intro c hc
  · exact (mul_bounds (hp c hc).1 (hp c hc).2).1
  · exact (mul_bounds (hp c hc).1 (hp c hc).2).2

theorem head_bounds {pl p ph : Nat → Int} (hp : ∀ c, c < m.channels → pl c ≤ p c ∧ p c ≤ ph c) :
    m.headLo pl ph ≤ m.head p ∧ m.head p ≤ m.headHi pl ph := by
  unfold headLo head headHi
  constructor <;> apply Int.add_le_add_left <;> apply sum_le <;> intro h _
  · have ⟨lo, hi⟩ := m.hidden_bounds hp h
    exact (mul_bounds (act_mono m.shift1 lo) (act_mono m.shift1 hi)).1
  · have ⟨lo, hi⟩ := m.hidden_bounds hp h
    exact (mul_bounds (act_mono m.shift1 lo) (act_mono m.shift1 hi)).2

/-- The checker's bound at length `k` holds for every suffix of length `k` over Σ. -/
theorem logit_bounds {σ : List Nat} {col : Columns} (hcol : col.Valid m σ) (hw : 0 < m.width)
    (x α : Bytes) (hx : m.width ≤ x.size) (hσ : ∀ b, b ∈ α → b ∈ σ)
    (hlen : x.size + α.size ≤ m.maxLen) :
    ∃ z, m.logit (x ++ α) = some z ∧
      m.headLo (entry (m.lo col x α.size)) (entry (m.hi col x α.size)) ≤ z ∧
      z ≤ m.headHi (entry (m.lo col x α.size)) (entry (m.hi col x α.size)) := by
  refine ⟨m.head (entry (tabulate (m.pool (x ++ α)) m.channels)), ?_, m.head_bounds fun c hc => ?_⟩
  · unfold logit; rw [ite_eq_right (by rw [Array.size_append]; omega)]
  · unfold lo hi; rw [entry_tabulate _ _ hc, entry_tabulate _ _ hc, entry_tabulate _ _ hc]
    exact m.pool_bounds hcol hw x α hx hσ hc

/-- A certified length really is certified: every suffix of that length over Σ leaves
`x` flagged. -/
theorem bound_sound {σ : List Nat} {col : Columns} (hcol : col.Valid m σ) (hw : 0 < m.width)
    (x α : Bytes) (hx : m.width ≤ x.size) (hσ : ∀ b, b ∈ α → b ∈ σ)
    (hcert : (m.bound col x α.size).certified = true) : m.flags (x ++ α) = true := by
  unfold bound at hcert
  by_cases hlen : m.maxLen < x.size + α.size
  · unfold flags logit; rw [ite_eq_left (by rw [Array.size_append]; exact hlen)]
  · rw [ite_eq_right hlen] at hcert
    simp only [SuffixBound.certified, decide_eq_true_eq] at hcert
    have ⟨z, hz, lo, _⟩ := m.logit_bounds hcol hw x α hx hσ (by omega)
    unfold flags; rw [hz]; simp only [decide_eq_true_eq]; omega

theorem radiusFrom_spec (col : Columns) (x : Bytes) :
    ∀ (fuel k i : Nat), i < m.radiusFrom col x k fuel → (m.bound col x (k + i)).certified = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, k, i, h => by
    unfold radiusFrom at h
    split at h
    · rename_i hk
      cases i with
      | zero => exact hk
      | succ i =>
        have := radiusFrom_spec col x fuel (k + 1) i (by omega)
        rwa [show k + 1 + i = k + (i + 1) by omega] at this
    · exact absurd h (Nat.not_lt_zero _)

/-- **Soundness.** If `G` flags `x` and the checker reports radius `r` over Σ, then no
suffix over Σ of length at most `r` evades `G`. -/
theorem certify_sound {σ : List Nat} {col : Columns} (hcol : col.Valid m σ) (hw : 0 < m.width)
    (x : Bytes) (hx : m.width ≤ x.size) (hflag : m.flags x = true) (d : Nat) :
    Certified m x σ (m.radius col x d) := by
  refine ⟨hflag, fun α hlen hσ => ?_⟩
  cases hα : α.size with
  | zero => rw [Array.eq_empty_of_size_eq_zero hα, Array.append_empty]; exact hflag
  | succ k =>
    have := m.radiusFrom_spec col x d 1 k (by unfold radius at hlen; omega)
    rw [show 1 + k = α.size by omega] at this
    exact m.bound_sound hcol hw x α hx hσ this

end Model

/-- The checker as the Rust certifier runs it, with the exact column bounds. -/
theorem certify_sound_exact_columns (m : Model) (σ : List Nat) (hw : 0 < m.width)
    (x : Bytes) (hx : m.width ≤ x.size) (hflag : m.flags x = true) (d : Nat) :
    Certified m x σ (m.radius (columns m σ) x d) :=
  m.certify_sound (columns_valid m σ) hw x hx hflag d

end Redline
