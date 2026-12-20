import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Low visits of a trajectory

Pair indices start at zero. The height function records integer parts
of pair minima. A gap greater than one gives strict increase of these
integer parts, and the ceiling of a gap is at most one plus their
difference. We state the single-edge exclusion in these units.
-/

namespace BDR.Sharp.Trajectory
open Finset

variable {h row : ℕ → ℕ} {S rows : Finset ℕ} {L U : ℕ}

/-- Lower visits may occur on opposite sides of consecutive pairs. -/
theorem minima_increase {a b : ℕ → ℕ} (ha : StrictMono a) (hb : StrictMono b) :
    StrictMono (fun i => min (a i) (b i)) := by
  intro i j hij
  have := ha hij
  have := hb hij
  dsimp
  omega

theorem predecessor_bound {a b : ℕ → ℕ} (ha : StrictMono a) (i : ℕ) :
    min (a i) (b i) ≤ b i ∧ min (a i) (b i) ≤ a (i+1) :=
  ⟨min_le_right _ _, (min_le_left _ _).trans (ha (Nat.lt_succ_self i)).le⟩

/-- The single-edge test excludes a cheap edge in the last quarter. -/
def LateCost (h : ℕ → ℕ) (s : Finset ℕ) : Prop :=
  1000000000 ≤ s.card → ∀ j ∈ s, 3*s.card < 4*(s.filter (· ≤ j)).card →
    s.card < 1000000 * (101 + (h j - h (j-1)))

def momentConstant : ℕ := 1008000000

/-- Charge the increase ending at j, clipping its left endpoint to L. -/
def charge (h : ℕ → ℕ) (L j : ℕ) : ℕ := h j - max L (h (j-1))

theorem charge_bound (mono : Monotone h) (bound : ∀ j ∈ S, h j ≤ U) :
    ∑ j ∈ S, charge h L j ≤ U - L := by
  induction S using Finset.induction_on_max generalizing U with
  | empty => simp
  | insert j s last ih =>
    have hj : j ∉ s := fun e => (last j e).false
    rw [sum_insert hj]
    have h₁ := bound j (mem_insert_self _ _)
    have h₂ := ih (U := h (j-1)) (fun i hi => mono (by have := last i hi; omega))
    have h₃ := mono (Nat.sub_le j 1)
    unfold charge at *
    omega

theorem count_bound (inc : StrictMono h) (bounds : ∀ j ∈ S, L ≤ h j ∧ h j ≤ U) :
    S.card ≤ 1 + (U-L) := by
  have aux : S.card ≤ (range (1+(U-L))).card := by
    apply card_le_card_of_injOn (fun i => h i - L)
    · intro i hi
      have := bounds i hi
      apply mem_range.mpr
      dsimp
      omega
    · intro i hi j hj he
      have := bounds i hi
      have := bounds j hj
      apply inc.injective
      dsimp at he
      omega
  simpa using aux

private theorem late_quarter (s : Finset ℕ) :
    s.card ≤ 4*(s.filter (fun j => 3*s.card < 4*(s.filter (· ≤ j)).card)).card := by
  let p := fun j => 3*s.card < 4*(s.filter (· ≤ j)).card
  let e := s.filter (fun j => ¬p j)
  have split : (s.filter p).card + e.card = s.card := card_filter_add_card_filter_not p
  change s.card ≤ 4*(s.filter p).card
  by_cases ne : e.Nonempty
  · let j := e.max' ne
    have hj : ¬p j := (mem_filter.mp (e.max'_mem ne)).2
    have sub : e ⊆ s.filter (· ≤ j) := fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1, le_max' _ _ hi⟩
    have := card_le_card sub
    unfold p at hj
    omega
  · have := not_nonempty_iff_eq_empty.mp ne
    rw [this, card_empty] at split
    omega

private theorem row_charge (inc : StrictMono h)
    (lower : ∀ j ∈ S, L ≤ h j) (test : LateCost h S) :
    S.card^2 ≤ 1000000000*S.card + 8000000 * ∑ j ∈ S, charge h L j := by
  by_cases many : 1000000000 ≤ S.card
  · let late := S.filter (fun j => 3*S.card < 4*(S.filter (· ≤ j)).card)
    have step (j : ℕ) (hj : j ∈ late) : S.card ≤ 2000000 * charge h L j := by
      obtain ⟨hjs,rank⟩ := mem_filter.mp hj
      have cost := test many j hjs rank
      have prev : ∃ i ∈ S, i < j := by
        by_contra! bad
        have sub : S.filter (· ≤ j) ⊆ {j} := by
          intro i hi
          obtain ⟨hi,hij⟩ := mem_filter.mp hi
          exact mem_singleton.mpr (le_antisymm hij (bad i hi))
        have := card_le_card sub
        rw [card_singleton] at this
        omega
      obtain ⟨i,hi,hij⟩ := prev
      have hL := (lower i hi).trans (inc.monotone (show i ≤ j-1 by omega))
      unfold charge
      rw [max_eq_right hL]
      omega
    have cost := sum_le_sum step
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at cost
    simp only [Nat.cast_id] at cost
    have total : ∑ j ∈ late, charge h L j ≤ ∑ j ∈ S, charge h L j :=
      sum_le_sum_of_subset (filter_subset _ _)
    have size := Nat.mul_le_mul_right S.card (show S.card ≤ 4*late.card from late_quarter S)
    rw [← pow_two, Nat.mul_assoc] at size
    omega
  · rw [sq]
    exact (Nat.mul_le_mul_right _ (le_of_not_ge many)).trans (Nat.le_add_right _ _)

/-- The discrete second moment estimate of Lemma D. -/
theorem second_moment (inc : StrictMono h) (bounds : ∀ j ∈ S, L ≤ h j ∧ h j ≤ U)
    (cover : ∀ j ∈ S, row j ∈ rows)
    (test : ∀ i ∈ rows, LateCost h (S.filter (fun j => row j = i))) :
    ∑ i ∈ rows, (S.filter (fun j => row j = i)).card^2 ≤ momentConstant * (1+(U-L)) := by
  have est := sum_le_sum (fun i hi => row_charge inc
    (fun j hj => (bounds j (mem_filter.mp hj).1).1) (test i hi))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_fiberwise_of_maps_to cover,
    sum_card_fiberwise_eq_card_filter, filter_true_of_mem cover] at est
  have count := count_bound inc bounds
  have cost := charge_bound (L := L) inc.monotone (fun j hj => (bounds j hj).2)
  unfold momentConstant
  omega

/-- Cauchy–Schwarz gives the square of the number of selected visits
on any prescribed set of rows. -/
theorem concentration (inc : StrictMono h) (bounds : ∀ j ∈ S, L ≤ h j ∧ h j ≤ U)
    (cover : ∀ j ∈ S, row j ∈ rows)
    (test : ∀ i ∈ rows, LateCost h (S.filter (fun j => row j = i))) :
    S.card^2 ≤ rows.card * (momentConstant * (1+(U-L))) := by
  have cs := rows.sum_mul_sq_le_sq_mul_sq (fun _ => (1 : ℕ))
    (fun i => (S.filter (fun j => row j = i)).card)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,
    sum_card_fiberwise_eq_card_filter, filter_true_of_mem cover] at cs
  exact cs.trans (Nat.mul_le_mul_left _ (second_moment inc bounds cover test))

/-! ## Two-step losses and dyadic ranges -/

/-- An integer upper bound for the exponent charged to a low visit.
The first two visits can be omitted when applying this bound. -/
def cost (h : ℕ → ℕ) (j : ℕ) := 101 + (h j - h (j-2))

private theorem two_step (inc : StrictMono h)
    (bounds : ∀ j ∈ S, L ≤ h (j-2) ∧ h j ≤ U) :
    ∑ j ∈ S, cost h j ≤ 101*S.card + 2*(U-L) := by
  let f (j) := h j + h (j-1)
  have mono : Monotone f := fun _ _ hij =>
    Nat.add_le_add (inc.monotone hij) (inc.monotone (Nat.sub_le_sub_right hij 1))
  have hu (j) (hj : j ∈ S) : f j ≤ 2*U := by
    have := (bounds j hj).2
    have := inc.monotone (Nat.sub_le j 1)
    unfold f
    omega
  have eq (j) (hj : j ∈ S) : cost h j = 101 + charge f (2*L) j := by
    have := (bounds j hj).1
    have := inc.monotone (show j-2 ≤ j-1 by omega)
    unfold cost charge f
    rw [show j-1-1 = j-2 by omega]
    omega
  rw [sum_congr rfl eq, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm _ 101]
  have := charge_bound (L := 2*L) mono hu
  omega

/-- The cost sum for an arbitrary subset of the lower trajectory. -/
theorem total_cost (inc : StrictMono h) (bound : ∀ j ∈ S, h j ≤ U) :
    ∑ j ∈ S, cost h j ≤ 103*(U+1) := by
  have a := count_bound (L := 0) inc (fun j hj => ⟨Nat.zero_le _,bound j hj⟩)
  have b := two_step (L := 0) inc (fun j hj => ⟨Nat.zero_le _,bound j hj⟩)
  omega

/-- At most two indices can charge increases beginning before L.
All the other two-step increases together cost at most twice the span. -/
theorem dyadic_span {k : ℕ} (inc : StrictMono h)
    (bounds : ∀ j ∈ S, L ≤ h j ∧ h j ≤ U)
    (many : 4 ≤ S.card) (high : ∀ j ∈ S, k ≤ cost h j) :
    S.card*k ≤ 206*(1+(U-L)) := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' ne
  let V := S.filter fun j => a+2 ≤ j
  have small : S ⊆ V ∪ {a, a+1} := by
    intro j hj
    have haj : a ≤ j := min'_le _ _ hj
    by_cases h : a+2 ≤ j
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,h⟩)
    · exact mem_union_right _ (by simp; omega)
  have size : S.card ≤ 2*V.card := by
    have := (card_le_card small).trans (card_union_le _ _)
    rw [card_insert_of_notMem (by simp),card_singleton] at this
    omega
  have inV (j) (hj : j ∈ V) : L ≤ h (j-2) ∧ h j ≤ U := by
    obtain ⟨hj,ha⟩ := mem_filter.mp hj
    exact ⟨(bounds _ (S.min'_mem ne)).1.trans (inc.monotone (show a ≤ j-2 by omega)),
      (bounds _ hj).2⟩
  have bill := two_step inc inV
  have price := sum_le_sum (s := V) (fun j hj => high j (mem_filter.mp hj).1)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at price
  have count := count_bound inc bounds
  have smallV : V.card ≤ S.card := card_le_card (filter_subset _ _)
  have mul := Nat.mul_le_mul_right k size
  rw [Nat.mul_assoc] at mul
  omega

/-- Removing all visits with costs exceeding the square root of the
height scale removes only a constant times its square root. -/
theorem expensive_count {A : ℕ} (inc : StrictMono h) (pos : 1 ≤ A)
    (bound : ∀ j ∈ S, h j ≤ 2*A) :
    (S.filter (fun j => A.sqrt < cost h j)).card ≤ 1236*A.sqrt := by
  let V := S.filter (fun j => A.sqrt < cost h j)
  have pr := sum_le_sum (s := V) (fun j hj =>
    show A.sqrt+1 ≤ cost h j from (mem_filter.mp hj).2)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at pr
  have hi := total_cost inc (fun j (hj : j ∈ V) => bound j (mem_filter.mp hj).1)
  have p : 1 ≤ A.sqrt := Nat.le_sqrt.mpr pos
  have le := Nat.lt_succ_sqrt A
  change A < (A.sqrt+1)*(A.sqrt+1) at le
  have ht := Nat.mul_le_mul_right (A.sqrt+1) (show A.sqrt+1 ≤ 2*A.sqrt by omega)
  rw [Nat.mul_assoc] at ht
  change V.card ≤ _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < A.sqrt+1 by omega)
  rw [Nat.mul_assoc]
  omega

/-! ## Counting the assignments in each group -/

/-- A failed cheap-edge test forces one of the two middle quartile
intervals to be short. The extra unit covers rounding heights down. -/
def ShortWindow (h : ℕ → ℕ) (S : Finset ℕ) (C : ℕ) : Prop :=
  ∃ (V : Finset ℕ) (L U : ℕ), V ⊆ S ∧ S.card ≤ 5*V.card ∧
    (∀ j ∈ V, L ≤ h j ∧ h j ≤ U) ∧ U-L ≤ 1 + 10000000*C

def CheapGroup (h : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  1000000000000 ≤ S.card ∧ ∀ j ∈ S, 1000000000000 * cost h j ≤ S.card

/-- The bound for a dyadic group in which the site scale is
below the square of the lower cost. The hypothesis is Case 1 applied
to the last occupied site. -/
theorem dyadic_count {k : ℕ} (inc : StrictMono h) (pos : 1 ≤ k)
    (band : ∀ j ∈ S, k ≤ cost h j ∧ cost h j < 2*k)
    (last : CheapGroup h S → ShortWindow h S (110*(k*k))) :
    S.card ≤ 10000000000000000*k := by
  by_contra! large
  have cheap : CheapGroup h S := by
    refine ⟨by omega,?_⟩
    intro j hj
    have := band j hj
    omega
  obtain ⟨V,L,U,sub,size,bounds,short⟩ := last cheap
  have span := dyadic_span inc bounds (by omega) (fun j hj => (band j (sub hj)).1)
  have sizes := Nat.mul_le_mul_right k size
  have lower := Nat.mul_le_mul_right k large.le
  rw [Nat.mul_assoc] at sizes
  rw [Nat.mul_assoc] at lower
  have kk := Nat.mul_le_mul pos pos
  omega

variable {site c : ℕ → ℕ} {pair : ℕ → Finset ℕ}

/-- The total cost counts each occupied site only once. The least
site cost times the number of occupied sites is at most this total. -/
private theorem cheap_site (ne : S.Nonempty) (site c : ℕ → ℕ) :
    ∃ i ∈ S.image site, (S.image site).card * c i ≤ ∑ j ∈ S.image site, c j := by
  obtain ⟨i,hi,least⟩ := (S.image site).exists_min_image c (ne.image _)
  have est := sum_le_sum least
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at est
  exact ⟨i,hi,est⟩

/-- The rows of a collection of occupied sites contain at most two
rows per site. This applies also to the first and last omitted pairs. -/
theorem pair_concentration (inc : StrictMono h)
    (bounds : ∀ j ∈ S, L ≤ h j ∧ h j ≤ U)
    (loc : ∀ j ∈ S, row j ∈ pair (site j)) (two : ∀ i, (pair i).card ≤ 2)
    (test : ∀ i, LateCost h (S.filter (fun j => row j = i))) :
    S.card^2 ≤ (S.image site).card * (2*momentConstant*(1+(U-L))) := by
  let V := (S.image site).biUnion pair
  have cover (j) (hj : j ∈ S) : row j ∈ V :=
    mem_biUnion.mpr ⟨site j,mem_image_of_mem _ hj,loc j hj⟩
  have size : V.card ≤ (S.image site).card*2 := by
    have est := (S.image site).sum_le_card_nsmul (fun i => (pair i).card) 2 (fun i _ => two i)
    rw [nsmul_eq_mul,Nat.cast_id] at est
    exact card_biUnion_le.trans est
  have est := (concentration inc bounds cover (fun i _ => test i)).trans
    (Nat.mul_le_mul_right _ size)
  simpa only [Nat.mul_assoc] using est

/-- Count a single early site using Case 1 or all the remaining
sites together using Case 2. In both applications the shortest
quartile window is controlled by the least occupied site cost. -/
theorem site_count {E : ℕ} (inc : StrictMono h) (pos : 1 ≤ E)
    (band : ∀ j ∈ S, cost h j ≤ E.sqrt)
    (loc : ∀ j ∈ S, row j ∈ pair (site j)) (two : ∀ i, (pair i).card ≤ 2)
    (test : ∀ V ⊆ S, ∀ i, LateCost h (V.filter (fun j => row j = i)))
    (sum : ∑ i ∈ S.image site, c i ≤ 113*E)
    (exclude : CheapGroup h S → ∀ i ∈ S.image site, ShortWindow h S (c i)) :
    S.card ≤ 10000000000000000*E.sqrt := by
  by_contra! large
  have pos' : 1 ≤ E.sqrt := Nat.le_sqrt.mpr pos
  have cheap : CheapGroup h S := by
    refine ⟨by omega,?_⟩
    intro j hj
    have := band j hj
    omega
  obtain ⟨i,hi,price⟩ := cheap_site (S := S) (card_pos.mp (by omega)) site c
  obtain ⟨V,L,U,sub,size,bounds,short⟩ := exclude cheap i hi
  have conc := pair_concentration inc bounds (fun j hj => loc j (sub hj)) two (test V sub)
  let w := (S.image site).card
  have hw : w ≤ 113*E := by
    have hc : 1 ≤ c i := by
      have := count_bound inc bounds
      omega
    exact (Nat.le_mul_of_pos_right w hc).trans (price.trans sum)
  have hsize : (V.image site).card ≤ w := card_le_card (image_mono site sub)
  have bound := conc.trans (Nat.mul_le_mul_right _ hsize)
  unfold momentConstant at bound
  rw [← Nat.mul_assoc, Nat.mul_comm w, Nat.mul_assoc] at bound
  have width := Nat.mul_le_mul_left w short
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm w 10000000] at width
  rw [Nat.mul_add, Nat.mul_one] at bound
  have price' : w * c i ≤ 113*E := price.trans sum
  have upper : V.card^2 ≤ 3000000000000000000*E := by omega
  have low := Nat.mul_le_mul large.le large.le
  have cap := Nat.mul_le_mul size size
  rw [Nat.mul_mul_mul_comm] at low cap
  rw [sq] at upper
  have scale := (Nat.lt_succ_sqrt E).le.trans
    (Nat.mul_le_mul (show E.sqrt.succ ≤ 2*E.sqrt by omega) (show E.sqrt.succ ≤ 2*E.sqrt by omega))
  rw [Nat.mul_mul_mul_comm] at scale
  have := Nat.mul_le_mul pos' pos'
  omega

/-! ## Summation over geometric height scales -/

private theorem square_mono {a b : ℕ} (h : a ≤ b) : a*a ≤ b*b := Nat.mul_le_mul h h

private theorem sqrt_step {s v w : ℕ} (hs : 101*(s*s) ≤ 100*90000*w) (hv : v*v ≤ w) :
    (s+v)*(s+v) ≤ 90000*w := by
  by_cases h : s ≤ 299*v
  · have := square_mono (show s+v ≤ 300*v by omega)
    rw [Nat.mul_mul_mul_comm 300 v 300 v] at this
    omega
  · have := square_mono (show 299*(s+v) ≤ 300*s by omega)
    rw [Nat.mul_mul_mul_comm 299 _ 299 _, Nat.mul_mul_mul_comm 300 _ 300 _] at this
    omega

/-- Rounding the geometric scales to integers is harmless if successive
nonempty scales still grow by at least a factor of 1.01. -/
theorem geometric_sum {I : Finset ℕ} {w : ℕ → ℕ} {B : ℕ}
    (growth : ∀ i ∈ I, ∀ j ∈ I, i < j → 101*w i ≤ 100*w j)
    (cap : ∀ i ∈ I, w i ≤ B) :
    ∑ i ∈ I, (w i).sqrt ≤ 600*B.sqrt := by
  suffices aux : (∑ i ∈ I, (w i).sqrt)*(∑ i ∈ I, (w i).sqrt) ≤ 90000*B by
    by_cases p : 1 ≤ B
    · have pos : 1 ≤ B.sqrt := Nat.le_sqrt.mpr p
      have bound := (Nat.lt_succ_sqrt B).trans_le (square_mono (show B.sqrt.succ ≤ 2*B.sqrt by omega))
      rw [Nat.mul_mul_mul_comm 2 _ 2 _] at bound
      by_contra! bad
      have h := square_mono bad.le
      rw [Nat.mul_mul_mul_comm 600 _ 600 _] at h
      omega
    · have := Nat.eq_zero_of_le_zero (show B ≤ 0 by omega)
      subst B
      simp only [Nat.mul_zero, nonpos_iff_eq_zero, Nat.mul_eq_zero, or_self] at aux
      rw [aux]
      exact Nat.zero_le _
  induction I using Finset.induction_on_max generalizing B with
  | empty => simp
  | insert a s last ih =>
    have ha : a ∉ s := fun e => (last a e).false
    have hsub : ∀ i ∈ s, i ∈ insert a s := fun _ hi => mem_insert_of_mem hi
    have bound (i) (hi : i ∈ s) : w i ≤ 100*w a / 101 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by
        rw [Nat.mul_comm]
        exact growth _ (hsub i hi) _ (mem_insert_self _ _) (last i hi))
    have smaller := ih (fun i hi j hj => growth i (hsub i hi) j (hsub j hj)) bound
    have acap := cap a (mem_insert_self _ _)
    rw [sum_insert ha, Nat.add_comm]
    apply sqrt_step _ ((Nat.sqrt_le _).trans acap)
    omega

/-- A finite cover by groups of geometrically increasing scale. No
disjointness is needed, since we seek an upper bound on the union. -/
def GeometricCover (S : Finset ℕ) (B : ℕ) (P : Finset ℕ → ℕ → Prop) : Prop :=
  ∃ (I : Finset ℕ) (w : ℕ → ℕ) (V : ℕ → Finset ℕ), S ⊆ I.biUnion V ∧
    (∀ i ∈ I, 1 ≤ w i ∧ w i ≤ B ∧ V i ⊆ S ∧ P (V i) (w i)) ∧
    (∀ i ∈ I, ∀ j ∈ I, i < j → 101*w i ≤ 100*w j)

theorem GeometricCover.bound {B C : ℕ} {P : Finset ℕ → ℕ → Prop}
    (groups : GeometricCover S B P)
    (each : ∀ V ⊆ S, ∀ a, 1 ≤ a → P V a → V.card ≤ C*a.sqrt) :
    S.card ≤ (C*600)*B.sqrt := by
  obtain ⟨I,w,V,sub,data,growth⟩ := groups
  have counts (i) (hi : i ∈ I) : (V i).card ≤ C*(w i).sqrt :=
    each _ (data _ hi).2.2.1 _ (data _ hi).1 (data _ hi).2.2.2
  have est := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum counts)
  rw [← mul_sum] at est
  rw [Nat.mul_assoc]
  exact est.trans (Nat.mul_le_mul_left C (geometric_sum growth (fun i hi => (data i hi).2.1)))

/-! ## The higher-trajectory bound -/

/-- The inputs needed for the two configuration exclusions in one
outer height band. The two rows of a higher pair are recorded by pair.
The sets in the last two fields cover the low visits remaining after
the initial omissions. -/
structure Band (h row : ℕ → ℕ) (S : Finset ℕ) (A : ℕ) where
  site : ℕ → ℕ
  pair : ℕ → Finset ℕ
  c : ℕ → ℕ
  loc : ∀ j ∈ S, row j ∈ pair (site j)
  two : ∀ i, (pair i).card ≤ 2
  height : ∀ j ∈ S, h j ≤ 2*A
  single : ∀ V ⊆ S, ∀ i, LateCost h (V.filter (fun j => row j = i))
  omitLow : Finset ℕ
  omitHigh : Finset ℕ
  lowSize : omitLow.card ≤ 2
  highSub : omitHigh ⊆ S
  highSize : (omitHigh.image site).card ≤ 5
  small : Finset ℕ
  large : Finset ℕ
  cover : S ⊆ omitLow ∪ omitHigh ∪ (S.filter (fun j => A.sqrt < cost h j)) ∪ small ∪ large
  smallSub : small ⊆ S
  siteGroups : GeometricCover small A (fun V E =>
    (∀ j ∈ V, cost h j ≤ E.sqrt) ∧
    (∑ i ∈ V.image site, c i) ≤ 113*E ∧
    ∃ (I : Finset ℕ) (F : ℕ → Finset ℕ), I.card ≤ 4 ∧ V ⊆ I.biUnion F ∧
      ∀ i ∈ I, F i ⊆ V ∧
        (CheapGroup h (F i) → ∀ j ∈ (F i).image site, ShortWindow h (F i) (c j)))
  costGroups : GeometricCover large A (fun V a =>
    ∃ k : ℕ, k*k = a ∧ (∀ j ∈ V, k ≤ cost h j ∧ cost h j < 2*k) ∧
      (CheapGroup h V → ShortWindow h V (110*a)))

private theorem omitted_count {A : ℕ} (inc : StrictMono h) (pos : 1 ≤ A)
    (B : Band h row S A) : B.omitHigh.card ≤ 1000000*A.sqrt := by
  have conc := pair_concentration (L := 0) inc
    (fun j hj => ⟨Nat.zero_le _,B.height j (B.highSub hj)⟩)
    (fun j hj => B.loc j (B.highSub hj)) B.two (B.single _ B.highSub)
  have est := conc.trans (Nat.mul_le_mul_right _ B.highSize)
  unfold momentConstant at est
  have p : 1 ≤ A.sqrt := Nat.le_sqrt.mpr pos
  have extra := (Nat.lt_succ_sqrt A).trans_le (square_mono (show A.sqrt.succ ≤ 2*A.sqrt by omega))
  rw [Nat.mul_mul_mul_comm 2 _ 2 _] at extra
  by_contra! bad
  have := square_mono bad.le
  rw [Nat.mul_mul_mul_comm 1000000 _ 1000000 _] at this
  rw [sq] at est
  omega

private theorem site_groups_count {A : ℕ} (inc : StrictMono h)
    (B : Band h row S A) : B.small.card ≤ (40000000000000000*600)*A.sqrt := by
  apply B.siteGroups.bound
  rintro V hv E pos ⟨band,price,I,F,few,sub,data⟩
  have counts (i) (hi : i ∈ I) : (F i).card ≤ 10000000000000000*E.sqrt := by
    have sf := (data i hi).1
    have all := sf.trans (hv.trans B.smallSub)
    exact site_count inc pos (fun j hj => band j (sf hj)) (fun j hj => B.loc j (all hj))
      B.two (fun U hu => B.single U (hu.trans all))
      ((sum_le_sum_of_subset (image_mono B.site sf)).trans price) (data i hi).2
  have est := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum counts)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at est
  have := est.trans (Nat.mul_le_mul_right _ few)
  omega

theorem band_count {A : ℕ} (inc : StrictMono h) (pos : 1 ≤ A) (B : Band h row S A) :
    S.card ≤ 31000000000000000000*A.sqrt := by
  have small := site_groups_count inc B
  have large : B.large.card ≤ (10000000000000000*600)*A.sqrt := by
    apply B.costGroups.bound
    rintro V _ a ha ⟨k,rfl,band,last⟩
    have hk : 1 ≤ k := by
      by_contra! h
      have e : k = 0 := by omega
      rw [e] at ha
      omega
    exact (dyadic_count inc hk band last).trans
      (Nat.mul_le_mul_left _ (Nat.le_sqrt.mpr le_rfl))
  have high := omitted_count inc pos B
  have low := B.lowSize
  have exp := expensive_count inc pos B.height
  have sz := card_le_card B.cover
  have first := card_union_le B.omitLow B.omitHigh
  have second := card_union_le (B.omitLow ∪ B.omitHigh) (S.filter (fun j => A.sqrt < cost h j))
  have third := card_union_le (B.omitLow ∪ B.omitHigh ∪ (S.filter (fun j => A.sqrt < cost h j))) B.small
  have fourth := card_union_le (B.omitLow ∪ B.omitHigh ∪
    (S.filter (fun j => A.sqrt < cost h j)) ∪ B.small) B.large
  have p : 1 ≤ A.sqrt := Nat.le_sqrt.mpr pos
  omega

def Bands (h row : ℕ → ℕ) (S : Finset ℕ) (D : ℕ) : Prop :=
  GeometricCover S D (fun V A => Nonempty (Band h row V A))

def higherConstant : ℕ := 31000000000000000000*600

/-- Lemma E after the two configuration exclusions. The counted
indices are the lower visits assigned to a pair of the upper path. -/
theorem higher_count {D : ℕ} (inc : StrictMono h) (bands : Bands h row S D) :
    S.card ≤ higherConstant * D.sqrt := by
  apply GeometricCover.bound bands
  rintro V _ a ha ⟨B⟩
  exact band_count inc ha B

end BDR.Sharp.Trajectory
