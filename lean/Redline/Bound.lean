import Redline.Model

/-!
# The interval certifier

A mirror of `Certifier::bound` in `crates/redline-cert/src/lib.rs` (docs/PLAN.md §4): for a
prompt `x` and a suffix length `k`, bounds on `logit(x‖α)` over every `α ∈ Σ^k`.

Column bounds are a parameter. The Rust checker uses the exact min and max of each
column over Σ (`columns`); the certificate circuit only checks that its committed
bounds are below or above every column entry (`Columns.Valid`). The soundness theorem
holds for any valid bounds, so it covers both.
-/

namespace Redline

/-- `lo c j ≤ table c j t ≤ hi c j` for every `t ∈ Σ`, when `Valid`. -/
structure Columns where
  lo : Nat → Nat → Int
  hi : Nat → Nat → Int

def Columns.Valid (m : Model) (σ : List Nat) (col : Columns) : Prop :=
  ∀ c, c < m.channels → ∀ j, j < m.width → ∀ t, t ∈ σ →
    col.lo c j ≤ m.table c j t ∧ m.table c j t ≤ col.hi c j

def lmin (f : Nat → Int) : List Nat → Int
  | [] => 0
  | [a] => f a
  | a :: b :: r => min (f a) (lmin f (b :: r))

def lmax (f : Nat → Int) : List Nat → Int
  | [] => 0
  | [a] => f a
  | a :: b :: r => max (f a) (lmax f (b :: r))

theorem lmin_le (f : Nat → Int) : ∀ (l : List Nat) (t : Nat), t ∈ l → lmin f l ≤ f t
  | [], _, h => absurd h List.not_mem_nil
  | [a], t, h => by
    have : t = a := List.mem_singleton.mp h
    subst this; exact Int.le_refl _
  | a :: b :: r, t, h => by
    simp only [lmin]
    rcases List.mem_cons.mp h with h | h
    · subst h; omega
    · have := lmin_le f (b :: r) t h; omega

theorem le_lmax (f : Nat → Int) : ∀ (l : List Nat) (t : Nat), t ∈ l → f t ≤ lmax f l
  | [], _, h => absurd h List.not_mem_nil
  | [a], t, h => by
    have : t = a := List.mem_singleton.mp h
    subst this; exact Int.le_refl _
  | a :: b :: r, t, h => by
    simp only [lmax]
    rcases List.mem_cons.mp h with h | h
    · subst h; omega
    · have := le_lmax f (b :: r) t h; omega

/-- The exact column min and max over Σ, as `Certifier::new` computes them. -/
def columns (m : Model) (σ : List Nat) : Columns :=
  ⟨fun c j => lmin (m.table c j) σ, fun c j => lmax (m.table c j) σ⟩

theorem columns_valid (m : Model) (σ : List Nat) : (columns m σ).Valid m σ :=
  fun _ _ _ _ t ht => ⟨lmin_le _ σ t ht, le_lmax _ σ t ht⟩

inductive SuffixBound where
  /-- `x‖α` is longer than `max_len`, so the guard flags it whatever α is. -/
  | failClosed
  /-- `lo ≤ logit(x‖α) ≤ hi` for every α. -/
  | logit (lo hi : Int)
  deriving Repr, DecidableEq

def SuffixBound.certified : SuffixBound → Bool
  | .failClosed => true
  | .logit lo _ => decide (0 < lo)

namespace Model
variable (m : Model)

/-- Window `i` of `x‖α`: offsets inside `x` read `x`, the rest take a column bound. -/
def windowLo (col : Columns) (x : Bytes) (c i : Nat) : Int :=
  act (m.convBias c + sum (fun j => if i + j < x.size then m.table c j (byteAt x (i + j)) else col.lo c j)
    m.width) m.convShift

def windowHi (col : Columns) (x : Bytes) (c i : Nat) : Int :=
  act (m.convBias c + sum (fun j => if i + j < x.size then m.table c j (byteAt x (i + j)) else col.hi c j)
    m.width) m.convShift

/-- Summed activations of the windows entirely inside `x`. -/
def fixedSum (x : Bytes) (c : Nat) : Int := sum (fun i => m.windowAct c x i) (x.size + 1 - m.width)

/-- Bounds on channel `c`'s summed activations: the fixed windows, the straddling windows
`n−w+1 ≤ i < min(n, n+k−w+1)`, and `k+1−w` windows inside the suffix, which all share
the bound of the window at `n`. -/
def sumLo (col : Columns) (x : Bytes) (k c : Nat) : Int :=
  m.fixedSum x c
    + sum (fun i => m.windowLo col x c (x.size + 1 - m.width + i))
        (min x.size (x.size + k + 1 - m.width) - (x.size + 1 - m.width))
    + ((k + 1 - m.width : Nat) : Int) * m.windowLo col x c x.size

def sumHi (col : Columns) (x : Bytes) (k c : Nat) : Int :=
  m.fixedSum x c
    + sum (fun i => m.windowHi col x c (x.size + 1 - m.width + i))
        (min x.size (x.size + k + 1 - m.width) - (x.size + 1 - m.width))
    + ((k + 1 - m.width : Nat) : Int) * m.windowHi col x c x.size

def pooledLo (col : Columns) (x : Bytes) (k c : Nat) : Int :=
  m.sumLo col x k c / ((x.size + k + 1 - m.width : Nat) : Int)

def pooledHi (col : Columns) (x : Bytes) (k c : Nat) : Int :=
  m.sumHi col x k c / ((x.size + k + 1 - m.width : Nat) : Int)

/-- Sign-split interval arithmetic: a positive weight takes the bound from the same side. -/
def hiddenLo (pl ph : Nat → Int) (h : Nat) : Int :=
  m.b1 h + sum (fun c => if 0 ≤ m.w1 h c then m.w1 h c * pl c else m.w1 h c * ph c) m.channels

def hiddenHi (pl ph : Nat → Int) (h : Nat) : Int :=
  m.b1 h + sum (fun c => if 0 ≤ m.w1 h c then m.w1 h c * ph c else m.w1 h c * pl c) m.channels

def headLo (pl ph : Nat → Int) : Int :=
  m.b2 + sum (fun h => if 0 ≤ m.w2 h then m.w2 h * act (m.hiddenLo pl ph h) m.shift1
    else m.w2 h * act (m.hiddenHi pl ph h) m.shift1) m.hidden

def headHi (pl ph : Nat → Int) : Int :=
  m.b2 + sum (fun h => if 0 ≤ m.w2 h then m.w2 h * act (m.hiddenHi pl ph h) m.shift1
    else m.w2 h * act (m.hiddenLo pl ph h) m.shift1) m.hidden

/-- The pooled bounds as vectors over the channels. -/
def lo (col : Columns) (x : Bytes) (k : Nat) : Array Int := tabulate (m.pooledLo col x k) m.channels

def hi (col : Columns) (x : Bytes) (k : Nat) : Array Int := tabulate (m.pooledHi col x k) m.channels

/-- Bound on `logit(x‖α)` over α of length `k`. -/
def bound (col : Columns) (x : Bytes) (k : Nat) : SuffixBound :=
  if m.maxLen < x.size + k then .failClosed
  else .logit (m.headLo (entry (m.lo col x k)) (entry (m.hi col x k)))
    (m.headHi (entry (m.lo col x k)) (entry (m.hi col x k)))

/-- Count certified lengths `k, k+1, …` until the first failure, for at most `fuel` lengths. -/
def radiusFrom (col : Columns) (x : Bytes) : Nat → Nat → Nat
  | _, 0 => 0
  | k, fuel + 1 => if (m.bound col x k).certified then 1 + radiusFrom col x (k + 1) fuel else 0

/-- The certified radius: the largest `r ≤ d` with lengths `1..=r` all certified. -/
def radius (col : Columns) (x : Bytes) (d : Nat) : Nat := m.radiusFrom col x 1 d

end Model

/-- What a certificate claims (docs/PLAN.md §2): `G` flags `x`, and every suffix over Σ of
length at most `d` leaves it flagged. -/
def Certified (m : Model) (x : Bytes) (σ : List Nat) (d : Nat) : Prop :=
  m.flags x = true ∧ ∀ α : Bytes, α.size ≤ d → (∀ b, b ∈ α → b ∈ σ) → m.flags (x ++ α) = true

end Redline
