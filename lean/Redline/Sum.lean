/-!
# Finite sums over `Int`

`sum f n = Σ_{i<n} f i`, with the handful of lemmas the soundness proof needs. Core
Lean only, so no Mathlib `Finset.sum`.
-/

namespace Redline

/-- `Σ_{i<n} f i`. -/
def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum f n + f n

@[simp] theorem sum_zero (f : Nat → Int) : sum f 0 = 0 := rfl

theorem sum_succ (f : Nat → Int) (n : Nat) : sum f (n + 1) = sum f n + f n := rfl

/-- Pointwise `≤` on `i < n` gives `≤` of the sums. -/
theorem sum_le {f g : Nat → Int} : ∀ {n : Nat}, (∀ i, i < n → f i ≤ g i) → sum f n ≤ sum g n
  | 0, _ => Int.le_refl 0
  | n + 1, h => by
    have ih := sum_le (n := n) (fun i hi => h i (by omega))
    have hn := h n (by omega)
    simp only [sum_succ]
    omega

theorem sum_congr {f g : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i = g i) : sum f n = sum g n :=
  Int.le_antisymm (sum_le fun i hi => by rw [h i hi]; exact Int.le_refl _)
    (sum_le fun i hi => by rw [h i hi]; exact Int.le_refl _)

/-- Split `[0, a + b)` into `[0, a)` and `[a, a + b)`. -/
theorem sum_add (f : Nat → Int) (a : Nat) : ∀ b : Nat, sum f (a + b) = sum f a + sum (fun i => f (a + i)) b
  | 0 => by simp
  | b + 1 => by
    rw [← Nat.add_assoc, sum_succ, sum_add f a b, sum_succ]
    omega

theorem sum_const (v : Int) : ∀ n : Nat, sum (fun _ => v) n = (n : Int) * v
  | 0 => by simp
  | n + 1 => by
    rw [sum_succ, sum_const v n, Int.natCast_succ, Int.add_mul, Int.one_mul]

/-- `f` on `0..n`, computed once into an array. Read back with `entry`, it is the same
function below `n`; it keeps the executable spec from recomputing a pooled feature for
every hidden unit. (A closure over a `let` would not do: the compiler moves the `let`
inside it.) -/
def tabulate (f : Nat → Int) (n : Nat) : Array Int := Array.ofFn (n := n) fun i => f i

def entry (a : Array Int) (i : Nat) : Int := a.getD i 0

theorem entry_tabulate (f : Nat → Int) (n : Nat) {i : Nat} (h : i < n) : entry (tabulate f n) i = f i := by
  simp [entry, tabulate, Array.getD, h]

end Redline
