import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
# Balanced swaps along a monotone comparison path

The two windows are described by multisets of pairs of grades.  Splitting
off the selected occurrences before swapping keeps track of multiplicity,
even when several swaps have identical endpoints.
-/

namespace BDR.Exchange

open Finset

/-- Excess above the cutoff.  We use integers for signed differences. -/
def excess (R : Multiset ℕ) (z : ℕ) : ℤ :=
  (R.map fun d => ((d - z : ℕ) : ℤ)).sum

/-- The number of occurrences at or above the threshold. -/
def countGE (R : Multiset ℕ) (z : ℕ) : ℤ :=
  (R.map fun d => if z ≤ d then (1 : ℤ) else 0).sum

def potential (n : ℕ) (R S : Multiset ℕ) : ℤ :=
  ∑ i ∈ range n, |countGE R (i+1) - countGE S (i+1)|

/-- Slack in the comparison at the point $(x,y)$. -/
def slack (M : ℤ) (R S : Multiset ℕ) (x y : ℕ) : ℤ :=
  M - (x : ℤ) * y - excess R x - excess S y

@[simp] theorem excess_add (R S : Multiset ℕ) (z : ℕ) :
    excess (R + S) z = excess R z + excess S z := by
  simp [excess]

@[simp] theorem countGE_add (R S : Multiset ℕ) (z : ℕ) :
    countGE (R + S) z = countGE R z + countGE S z := by
  simp [countGE]

@[simp] theorem excess_zero (R : Multiset ℕ) : excess R 0 = (R.sum : ℤ) := by
  induction R using Multiset.induction_on with
  | empty => simp [excess]
  | cons d R ih => simp [excess] at ih ⊢

theorem excess_step (R : Multiset ℕ) (z : ℕ) :
    excess R z - excess R (z+1) = countGE R (z+1) := by
  induction R using Multiset.induction_on with
  | empty => simp [excess, countGE]
  | cons d R ih =>
    simp only [excess, countGE, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    split <;> omega

/-- A pair stores its smaller and larger grade in that order. -/
structure Window where
  lo : ℕ
  hi : ℕ
  pairs : Multiset (ℕ × ℕ)
  inside : ∀ p ∈ pairs, lo ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ hi

namespace Window

variable (W : Window)

def lower : Multiset ℕ := W.pairs.map Prod.fst
def upper : Multiset ℕ := W.pairs.map Prod.snd
def gain : ℤ := (W.upper.sum : ℤ) - W.lower.sum

theorem gain_eq_sum :
    W.gain = ((W.pairs.map fun p => (p.2 - p.1 : ℕ)).sum : ℤ) := by
  obtain ⟨a,b,p,hp⟩ := W
  simp only [gain, upper, lower]
  induction p using Multiset.induction_on with
  | empty => simp
  | cons x p ih =>
    have hx := hp x (by simp)
    have h := ih (fun y hy => hp y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    omega

/-- Change in excess when the larger grades replace the smaller ones. -/
def change (z : ℕ) : ℤ := excess W.upper z - excess W.lower z
def increment (z : ℕ) : ℤ := countGE W.upper z - countGE W.lower z

theorem change_step (z : ℕ) :
    W.change z - W.change (z+1) = W.increment (z+1) := by
  have hu := excess_step W.upper z
  have hl := excess_step W.lower z
  unfold change increment
  omega

theorem increment_nonneg (z : ℕ) : 0 ≤ W.increment z := by
  obtain ⟨a,b,p,hp⟩ := W
  simp only [increment, countGE, lower, upper, Multiset.map_map, Function.comp_apply]
  induction p using Multiset.induction_on with
  | empty => simp
  | cons x p ih =>
    have hx := hp x (by simp)
    have h := ih (fun y hy => hp y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    split <;> split <;> omega

theorem change_antitone : Antitone W.change := by
  apply antitone_nat_of_succ_le
  intro z
  have h := W.change_step z
  have hp := W.increment_nonneg (z+1)
  omega

@[simp] theorem change_zero : W.change 0 = W.gain := by
  simp [change, gain]

theorem change_before {z : ℕ} (hz : z ≤ W.lo) : W.change z = W.gain := by
  obtain ⟨a,b,p,hp⟩ := W
  change z ≤ a at hz
  simp only [change, gain, lower, upper, excess, Multiset.map_map, Function.comp_apply]
  induction p using Multiset.induction_on with
  | empty => simp
  | cons x p ih =>
    have hx := hp x (by simp)
    have h := ih (fun y hy => hp y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    omega

theorem change_after {z : ℕ} (hz : W.hi ≤ z) : W.change z = 0 := by
  obtain ⟨a,b,p,hp⟩ := W
  change b ≤ z at hz
  simp only [change, lower, upper, excess, Multiset.map_map, Function.comp_apply]
  induction p using Multiset.induction_on with
  | empty => simp
  | cons x p ih =>
    have hx := hp x (by simp)
    have h := ih (fun y hy => hp y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    omega

theorem change_bounds (z : ℕ) : 0 ≤ W.change z ∧ W.change z ≤ W.gain := by
  have hl := W.change_antitone (Nat.zero_le z)
  have hr := W.change_antitone (le_max_left z W.hi)
  rw [W.change_after (le_max_right z W.hi)] at hr
  rw [W.change_zero] at hl
  exact ⟨hr, hl⟩

theorem increment_support {z : ℕ} (h : 0 < W.increment (z+1)) :
    W.lo < z+1 ∧ z+1 ≤ W.hi := by
  have hd := W.change_step z
  constructor
  · by_contra h'
    rw [W.change_before (z := z) (by omega), W.change_before (by omega)] at hd
    omega
  · by_contra h'
    rw [W.change_after (z := z) (by omega), W.change_after (by omega)] at hd
    omega

theorem sum_increment {n : ℕ} (hn : W.hi ≤ n) :
    ∑ z ∈ range n, W.increment (z+1) = W.gain := by
  simp_rw [← W.change_step]
  rw [sum_range_sub', W.change_zero, W.change_after hn, sub_zero]

end Window

/-- The combined change vanishes outside the two windows and equals
the common gain between them. -/
structure Profile (X Y : Window) (δ : ℤ) (D : ℕ → ℤ) : Prop where
  bounds : ∀ z, 0 ≤ D z ∧ D z ≤ δ
  left : ∀ z, z ≤ Y.lo → D z = 0
  right : ∀ z, X.hi ≤ z → D z = 0
  between : ∀ z, Y.hi ≤ z → z ≤ X.lo → D z = δ

/-- Equal gains on the two windows produce the required profile. -/
theorem swap_profile (X Y : Window) (hsep : Y.hi ≤ X.lo)
    (hEq : X.gain = Y.gain) (hpos : 0 < X.gain) :
    Profile X Y X.gain (fun z => X.change z - Y.change z) := by
  have hx : X.lo < X.hi := by
    by_contra h
    have hu := X.change_before (le_refl X.lo)
    have hv := X.change_after (z := X.lo) (by omega)
    omega
  have hy : Y.lo < Y.hi := by
    by_contra h
    have hu := Y.change_before (le_refl Y.lo)
    have hv := Y.change_after (z := Y.lo) (by omega)
    omega
  constructor
  · intro z
    have hX := X.change_bounds z
    have hY := Y.change_bounds z
    by_cases h : z ≤ X.lo
    · rw [X.change_before h]
      omega
    · rw [Y.change_after (z := z) (by omega)]
      omega
  · intro z h
    rw [X.change_before (z := z) (by omega), Y.change_before h, hEq, sub_self]
  · intro z h
    rw [X.change_after h, Y.change_after (z := z) (by omega), sub_self]
  · intro z h h'
    rw [X.change_before h', Y.change_after h, sub_zero]

variable {ι : Type*} [LinearOrder ι] {x y : ι → ℕ}

/-- Two old corners, given by their positions on the path. -/
structure Flanked (X Y : Window) (x y : ι → ℕ) : Prop where
  decreasing : Antitone x
  increasing : Monotone y
  cornerA : ∃ a, X.hi ≤ x a ∧ Y.hi ≤ y a
  cornerB : ∃ b, x b ≤ Y.lo ∧ y b ≤ X.lo

/-- At a point before A or after B, the first change is zero.
At every other point, the second change is maximal. -/
theorem Profile.compare {X Y : Window} {δ : ℤ} {D : ℕ → ℤ}
    (p : Profile X Y δ D) (h : Flanked X Y x y) (i : ι) :
    D (x i) ≤ D (y i) := by
  obtain ⟨a, xa, ya⟩ := h.cornerA
  obtain ⟨b, xb, yb⟩ := h.cornerB
  rcases le_total i a with hi | hi
  · rw [p.right _ (xa.trans (h.decreasing hi))]
    exact (p.bounds _).1
  rcases le_total b i with hj | hj
  · rw [p.left _ ((h.decreasing hj).trans xb)]
    exact (p.bounds _).1
  rw [p.between _ (ya.trans (h.increasing hi)) ((h.increasing hj).trans yb)]
  exact (p.bounds _).2

/-- All old comparisons survive when the excesses change by D and -D. -/
theorem Profile.preserves {X Y : Window} {δ M : ℤ} {D : ℕ → ℤ}
    {R S R' S' : Multiset ℕ} (p : Profile X Y δ D)
    (h : Flanked X Y x y) (hR : ∀ z, excess R' z - excess R z = D z)
    (hS : ∀ z, excess S' z - excess S z = -D z) (i : ι) :
    slack M R S (x i) (y i) ≤ slack M R' S' (x i) (y i) := by
  have hx := hR (x i)
  have hy := hS (y i)
  have hd := p.compare h i
  unfold slack
  omega

/-- Each unit of a swap adds two to the absolute count difference.
Repeated swaps at the same threshold are included in u and v. -/
theorem abs_delta {d u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 < u → 0 < d) (hn : 0 < v → d < 0) :
    |d + 2 * (u - v)| = |d| + 2 * (u + v) := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd, abs_of_nonneg (show 0 ≤ d + 2 * (u-v) by omega)]
    omega
  · rw [abs_of_nonpos hd, abs_of_nonpos (show d + 2 * (u-v) ≤ 0 by omega)]
    omega

/-- Sum the signed threshold increments over all grades. -/
theorem potential_delta {n : ℕ} {R S R' S' : Multiset ℕ} {u v : ℕ → ℤ}
    {δ : ℤ} (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z)
    (hp : ∀ z, 0 < u z → countGE S z < countGE R z)
    (hn : ∀ z, 0 < v z → countGE R z < countGE S z)
    (hchange : ∀ z, countGE R' z - countGE S' z =
      countGE R z - countGE S z + 2 * (u z - v z))
    (hsu : ∑ z ∈ range n, u (z+1) = δ)
    (hsv : ∑ z ∈ range n, v (z+1) = δ) :
    potential n R' S' = potential n R S + 4 * δ := by
  calc
    _ = ∑ i ∈ range n, (|countGE R (i+1) - countGE S (i+1)| +
            2 * (u (i+1) + v (i+1))) := by
      apply sum_congr rfl
      intro i _
      rw [hchange]
      exact abs_delta (hu _) (hv _) (fun h => sub_pos.mpr (hp _ h))
        (fun h => sub_neg.mpr (hn _ h))
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, hsu, hsv]
      unfold potential
      omega

/-- The unused occurrences U, the smaller grades of X, and the larger
grades of Y. Swapping both windows replaces this by side U Y X. -/
def side (U : Multiset ℕ) (X Y : Window) : Multiset ℕ :=
  U + X.lower + Y.upper

theorem side_union (U V : Multiset ℕ) (X Y : Window) :
    side U Y X + side V X Y = side U X Y + side V Y X := by
  unfold side
  ac_rfl

theorem side_card (U : Multiset ℕ) (X Y : Window) :
    (side U Y X).card = (side U X Y).card := by
  simp [side, Window.upper, Window.lower]
  omega

theorem side_change (U : Multiset ℕ) (X Y : Window) (z : ℕ) :
    excess (side U Y X) z - excess (side U X Y) z =
      X.change z - Y.change z := by
  simp only [side, excess_add, Window.change]
  omega

theorem side_sum (U : Multiset ℕ) (X Y : Window) (h : X.gain = Y.gain) :
    (side U Y X).sum = (side U X Y).sum := by
  have hd := side_change U X Y 0
  rw [excess_zero, excess_zero, Window.change_zero, Window.change_zero, h] at hd
  omega

theorem count_difference (U V : Multiset ℕ) (X Y : Window) (z : ℕ) :
    countGE (side U Y X) z - countGE (side V X Y) z =
      countGE (side U X Y) z - countGE (side V Y X) z +
        2 * (X.increment z - Y.increment z) := by
  simp only [side, countGE_add, Window.increment]
  omega

/-- The sign information needed from the contact windows. -/
def Window.favors (W : Window) (R S : Multiset ℕ) : Prop :=
  ∀ z, W.lo < z → z ≤ W.hi → countGE S z < countGE R z

theorem Window.favors.at_increment {W : Window} {R S : Multiset ℕ}
    (h : W.favors R S) (z : ℕ) (hz : 0 < W.increment z) :
    countGE S z < countGE R z := by
  cases z with
  | zero =>
    have h0 : W.increment 0 = 0 := by
      simp [Window.increment, countGE, Window.upper, Window.lower]
    omega
  | succ i =>
    have hs := W.increment_support hz
    exact h _ hs.1 hs.2

theorem side_potential {n : ℕ} {U V : Multiset ℕ} {X Y : Window}
    (hx : X.hi ≤ n) (hy : Y.hi ≤ n) (hEq : X.gain = Y.gain)
    (hX : X.favors (side U X Y) (side V Y X))
    (hY : Y.favors (side V Y X) (side U X Y)) :
    potential n (side U Y X) (side V X Y) =
      potential n (side U X Y) (side V Y X) + 4 * X.gain := by
  exact potential_delta X.increment_nonneg Y.increment_nonneg
    hX.at_increment hY.at_increment (count_difference U V X Y)
    (X.sum_increment hx) ((Y.sum_increment hy).trans hEq.symm)

/-- Equal side sums and all comparisons on the fixed path. -/
def Feasible (M : ℤ) (x y : ι → ℕ) (R S : Multiset ℕ) : Prop :=
  (R.sum : ℤ) = M ∧ (S.sum : ℤ) = M ∧ ∀ i, 0 ≤ slack M R S (x i) (y i)

theorem side_feasible {M : ℤ} {U V : Multiset ℕ} {X Y : Window}
    (hsep : Y.hi ≤ X.lo) (hEq : X.gain = Y.gain) (hpos : 0 < X.gain)
    (hpath : Flanked X Y x y)
    (hold : Feasible M x y (side U X Y) (side V Y X)) :
    Feasible M x y (side U Y X) (side V X Y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [side_sum U X Y hEq]
    exact hold.1
  · rw [side_sum V Y X hEq.symm]
    exact hold.2.1
  · intro i
    refine (hold.2.2 i).trans ((swap_profile X Y hsep hEq hpos).preserves
      hpath (side_change U X Y) ?_ i)
    intro z
    rw [side_change]
    omega

/-- A potential maximizer among all partitions certified by the same
path cannot admit two such collections of equal positive gain. The
multiset decomposition is exactly the disjointness condition on the swaps. -/
theorem no_equal_swaps {M : ℤ} {n : ℕ} {U V : Multiset ℕ} {X Y : Window}
    (hx : X.hi ≤ n) (hy : Y.hi ≤ n) (hsep : Y.hi ≤ X.lo)
    (hpath : Flanked X Y x y)
    (hold : Feasible M x y (side U X Y) (side V Y X))
    (hmax : ∀ A B, A + B = side U X Y + side V Y X →
      Feasible M x y A B →
      potential n A B ≤ potential n (side U X Y) (side V Y X))
    (hX : X.favors (side U X Y) (side V Y X))
    (hY : Y.favors (side V Y X) (side U X Y))
    (hEq : X.gain = Y.gain) (hpos : 0 < X.gain) : False := by
  have hle := hmax _ _ (side_union U V X Y) (side_feasible hsep hEq hpos hpath hold)
  rw [side_potential hx hy hEq hX hY] at hle
  omega

end BDR.Exchange
