import BDR.GridPhaseData
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Fintype.Prod

/-! # Approximating frequent residue and phase classes -/

namespace BDR.Sharp

open Finset

variable {ι : Type*} {I : Finset ι} {bad : ι → Finset ι} {res : ι → ℤ}
  {β : ι → ℝ} {R g : ℕ}

/-- A greedy choice of any requested number of independent entries. -/
theorem free_of_card (bound : ∀ i, (bad i).card ≤ 21)
    (symm : ∀ i j, i ∈ bad j → j ∈ bad i) (self : ∀ i, i ∈ bad i)
    {k : ℕ} (count : 21*k ≤ I.card) :
    ∃ J ⊆ I, Free bad J ∧ J.card = k := by
  classical
  induction k generalizing I with
  | zero => exact ⟨∅,empty_subset _,by simp [Free],rfl⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < I.card)
    have h : 21*k ≤ (I \ bad i).card :=
      le_trans (by have := bound i; omega) (le_card_sdiff (bad i) I)
    obtain ⟨J,hJ,free,n⟩ := ih h
    have gap (j) (hj : j ∈ J) : j ∉ bad i := (mem_sdiff.mp (hJ hj)).2
    have hnot : i ∉ J := fun h => gap i h (self i)
    refine ⟨insert i J, insert_subset hi (hJ.trans sdiff_subset), ?_, by rw [card_insert_of_notMem hnot, n]⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact (ne rfl).elim
    · exact fun h => gap _ hb' (symm _ _ h)
    · exact gap _ ha'
    · exact free a ha' b hb' ne

private theorem multiply_error {x u : ℝ} (hx : 64 ≤ x)
    (hu : 1/x^20 < |u|) (hu' : |u| ≤ 1/x^4) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ 2*x^20 ∧
      ∃ z : ℤ, 1/x^3 ≤ k*u - z ∧ (k:ℝ)*u - z ≤ 2/x^3 := by
  have hx' : 0 < x := by linarith
  have h1 : 1 ≤ x := by linarith
  have h3 : 2 < x^3 := by
    exact lt_of_lt_of_le (by linarith : 2 < x^1) (pow_le_pow_right₀ h1 (by decide))
  have h4 : 1/x^4 ≤ 1/x^3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  have hsmall : 2/x^3 < 1 := (div_lt_one (by positivity)).mpr h3
  have step (y : ℝ) (hy : 0 < y) (hy' : y ≤ 1) :
      ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ 2*x^20 ∧
        y ≤ k*|u| ∧ (k:ℝ)*|u| ≤ y + 1/x^3 := by
    let k := ⌈y/|u|⌉₊
    have hp : 0 < |u| := lt_trans (by positivity) hu
    have h : (k : ℝ) < y/|u| + 1 := Nat.ceil_lt_add_one (by positivity)
    have h' : y/|u| ≤ x^20 := by
      rw [div_le_iff₀ hp, mul_comm]
      exact hy'.trans ((div_lt_iff₀ (by positivity)).mp hu).le
    refine ⟨k, Nat.ceil_pos.mpr (by positivity), by linarith [one_le_pow₀ h1 (n := 20)],
      (div_le_iff₀ hp).mp (Nat.le_ceil _), ?_⟩
    have := mul_lt_mul_of_pos_right h hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at this
    linarith
  have half : 2/x^3 = 2 * (1/x^3) := by ring
  have hp : 0 < 1/x^3 := by positivity
  rcases le_total 0 u with h | h
  · obtain ⟨k,hk,hk',hl,hr⟩ := step (1/x^3) (by positivity) (by linarith)
    rw [abs_of_nonneg h] at hl hr
    exact ⟨k,hk,hk',0,by simpa using hl,by push_cast; linarith⟩
  · obtain ⟨k,hk,hk',hl,hr⟩ := step (1-2/x^3) (by linarith) (by linarith)
    rw [abs_of_nonpos h] at hl hr
    exact ⟨k,hk,hk',-1,by push_cast; linarith,by push_cast; linarith⟩

private theorem residual_bound {x : ℝ} (hx : 64 ≤ x) :
    2/x^3 + x^26 * (1/x^80) ≤ 1/x^2 := by
  have hp : 0 < x := by linarith
  have h : x^26 * (1/x^80) = 1/x^54 := by field_simp
  rw [h]
  have hs : 1/x^54 ≤ 1/x^3 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith) (by decide))
  apply le_trans (add_le_add le_rfl hs)
  field_simp
  linarith

/-- Repeating a class gives an independent selection arbitrarily close
to the specified multiple of the left endpoint of its bin. -/
private theorem forbidden_repeat (forbidden : PhaseForbidden I bad res β R g)
    (hR : 64 ≤ R) (bound : ∀ i, (bad i).card ≤ 21)
    (symm : ∀ i j, i ∈ bad j → j ∈ bad i) (self : ∀ i, i ∈ bad i)
    {K : Finset ι} (sub : K ⊆ I) (many : R^40 ≤ K.card) {c : ℝ} {r : ℤ}
    (residue : ∀ i ∈ K, (g : ℤ) ∣ res i - r)
    (bin : ∀ i ∈ K, c ≤ Int.fract (β i) ∧ Int.fract (β i) ≤ c + 1/(R:ℝ)^80)
    {n : ℕ} (nsmall : n ≤ R^26) (ng : g ∣ n)
    {z : ℤ} (lo : 1/(R:ℝ)^3 ≤ n*c - z) (hi : (n:ℝ)*c - z ≤ 2/(R:ℝ)^3) : False := by
  have hR' : (64:ℝ) ≤ R := by exact_mod_cast hR
  have hr : (1:ℝ) ≤ R := by linarith
  have count : 21*n ≤ K.card := by
    calc
      _ ≤ R * R^26 := Nat.mul_le_mul (by omega) nsmall
      _ = R^27 := by rw [pow_succ' R 26]
      _ ≤ R^40 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := many
  obtain ⟨J,Jsub,hfree,hcard⟩ := free_of_card bound symm self count
  have div : (g : ℤ) ∣ ∑ i ∈ J, res i := by
    have hd := Finset.dvd_sum (s := J) (f := fun i => res i - r) (fun i hi => residue i (Jsub hi))
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard] at hd
    exact (dvd_sub_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr ng) r)).mp hd
  let η := (∑ i ∈ J, Int.fract (β i)) - z
  apply forbidden J (Jsub.trans sub) hfree div η
  · refine ⟨-(∑ i ∈ J, ⌊β i⌋) - z, ?_⟩
    simp only [η, Int.fract, sum_sub_distrib, Int.cast_sub, Int.cast_neg, Int.cast_sum]
    ring
  · have hs := sum_le_sum (s := J) (fun i hi => (bin i (Jsub hi)).1)
    rw [sum_const, nsmul_eq_mul, hcard] at hs
    exact (one_div_le_one_div_of_le (by positivity : 0 < (R:ℝ)^3)
      (pow_le_pow_right₀ hr (by decide))).trans (lo.trans (sub_le_sub hs le_rfl))
  · have hs := sum_le_sum (s := J) (fun i hi => (bin i (Jsub hi)).2)
    rw [sum_const, nsmul_eq_mul, hcard, mul_add] at hs
    have hn : (n:ℝ) ≤ (R:ℝ)^26 := by exact_mod_cast nsmall
    apply le_trans _ (residual_bound hR')
    unfold η
    linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ 1/(R:ℝ)^80 by positivity)]

private theorem class_center (forbidden : PhaseForbidden I bad res β R g)
    (hR : 64 ≤ R) (hg : 0 < g) (hgR : g < R) (bound : ∀ i, (bad i).card ≤ 21)
    (symm : ∀ i j, i ∈ bad j → j ∈ bad i) (self : ∀ i, i ∈ bad i)
    {K : Finset ι} (sub : K ⊆ I) {c : ℝ} {r : ℤ}
    (residue : ∀ i ∈ K, (g : ℤ) ∣ res i - r)
    (bin : ∀ i ∈ K, c ≤ Int.fract (β i) ∧ Int.fract (β i) ≤ c + 1/(R:ℝ)^80)
    (many : R^40 ≤ K.card) :
    ∃ b : ℝ, |c - b| ≤ 1/(R:ℝ)^20 ∧ ∃ n : ℕ, 0 < n ∧ n ≤ R^5 ∧ Whole (n*b) := by
  have hR' : (64:ℝ) ≤ R := by exact_mod_cast hR
  have hr : (0:ℝ) < R := by linarith
  obtain ⟨d,hd,hd',near⟩ := Real.exists_nat_abs_mul_sub_round_le (g*c)
    (by positivity : (0:ℕ) < R^4)
  let b := round (d * (g*c))
  let u := (d:ℝ) * (g*c) - b
  have hu : |u| ≤ 1/(R:ℝ)^4 := by
    apply near.trans
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have strict : |u| ≤ 1/(R:ℝ)^20 := by
    by_contra! large
    obtain ⟨k,hk,hk',z,lo,hi⟩ := multiply_error hR' large hu
    have hn : k*d*g ≤ R^26 := by
      have hkr : k ≤ 2*R^20 := by exact_mod_cast hk'
      calc
        _ ≤ (2*R^20)*R^4*R := Nat.mul_le_mul (Nat.mul_le_mul hkr hd') hgR.le
        _ = 2*R^25 := by ring
        _ ≤ R*R^25 := Nat.mul_le_mul_right _ (by omega)
        _ = R^26 := by ring
    apply forbidden_repeat forbidden hR bound symm self sub many residue bin hn
      (dvd_mul_left _ _) (z := (k : ℤ)*b + z)
    · unfold u at lo
      push_cast
      linarith
    · unfold u at hi
      push_cast
      linarith
  have dn : d*g ≤ R^5 := (Nat.mul_le_mul hd' hgR.le).trans_eq (pow_succ R 4).symm
  have hdg : (1:ℝ) ≤ (d:ℝ)*g := by exact_mod_cast Nat.mul_pos hd hg
  refine ⟨b / ((d:ℝ)*g), ?_, d*g, Nat.mul_pos hd hg, dn, b, ?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)*g by positivity)
    have mulabs (x : ℝ) : (d:ℝ)*g * |x| = |(d:ℝ)*g*x| := by rw [abs_mul, abs_of_pos (by positivity : 0 < (d:ℝ)*g)]
    rw [mulabs, mul_sub, mul_div_cancel₀ _ (by positivity), mul_assoc]
    exact strict.trans (le_mul_of_one_le_left (by positivity) hdg)
  · rw [Nat.cast_mul, mul_div_cancel₀ _ (by positivity)]

/-- Choose a rational phase for each class with sufficiently many
entries. Lifting back by the integer part of the original phase
makes the approximation valid on the real line. -/
theorem PhaseForbidden.classes (forbidden : PhaseForbidden I bad res β R g)
    (hR : 64 ≤ R) (hg : 0 < g) (hgR : g < R) (bound : ∀ i, (bad i).card ≤ 21)
    (symm : ∀ i j, i ∈ bad j → j ∈ bad i) (self : ∀ i, i ∈ bad i) :
    ∃ (S : Finset ι) (b : ι → ℝ), S ⊆ I ∧ I.card ≤ S.card + R^121 ∧
      (∀ i ∈ S, |β i - b i| ≤ 2/(R : ℝ)^20) ∧
      (∀ i ∈ S, ∃ d : ℕ, 0 < d ∧ d ≤ R^5 ∧ Whole ((d : ℝ)*b i)) ∧
      ∀ i ∈ S, ∃ K ⊆ S, R^40 ≤ K.card ∧ ∀ j ∈ K,
        (g : ℤ) ∣ res j - res i ∧ Whole (b j - b i) := by
  classical
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hr : (0:ℝ) < R := by linarith
  let C := Fin g × Fin (R^80)
  let code : ι → C := fun i =>
    ⟨⟨(res i % (g:ℤ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).mpr
      (Int.emod_lt_of_pos _ (by positivity))⟩,
      ⟨⌊Int.fract (β i) * (R:ℝ)^80⌋₊,
        (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (by positivity))).mpr (by
          rw [Nat.cast_pow]
          exact mul_lt_of_lt_one_left (by positivity) (Int.fract_lt_one _))⟩⟩
  let K := fun c : C => I.filter (fun i => code i = c)
  let center := fun c : C => (c.2.val : ℝ) / (R:ℝ)^80
  have residue (c : C) (i) (hi : i ∈ K c) : (g:ℤ) ∣ res i - c.1.val := by
    have hc := (mem_filter.mp hi).2
    subst c
    apply Int.ModEq.dvd
    change ((res i % (g:ℤ)).toNat : ℤ) % g = res i % g
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.emod_emod]
  have bin (c : C) (i) (hi : i ∈ K c) :
      center c ≤ Int.fract (β i) ∧ Int.fract (β i) ≤ center c + 1/(R:ℝ)^80 := by
    have hc := (mem_filter.mp hi).2
    subst c
    dsimp only [center, code]
    rw [← add_div, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    exact ⟨Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (by positivity)), (Nat.lt_floor_add_one _).le⟩
  have centers (c : C) : ∃ t : ℝ, R^40 ≤ (K c).card →
      |center c - t| ≤ 1/(R:ℝ)^20 ∧ ∃ n : ℕ, 0 < n ∧ n ≤ R^5 ∧ Whole (n*t) := by
    by_cases h : R^40 ≤ (K c).card
    · obtain ⟨t, ht⟩ := class_center forbidden hR hg hgR bound symm self
        (filter_subset _ I) (residue c) (bin c) h
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose t ht using centers
  let b := fun i => (⌊β i⌋:ℝ) + t (code i)
  let S := I.filter (fun i => R^40 ≤ (K (code i)).card)
  have mem (i) (hi : i ∈ S) : i ∈ K (code i) := mem_filter.mpr ⟨(mem_filter.mp hi).1,rfl⟩
  refine ⟨S,b,filter_subset _ I,?_,?_,?_,?_⟩
  · let small := univ.filter (fun c : C => (K c).card < R^40)
    have cov : I ⊆ S ∪ small.biUnion K := by
      intro i hi
      rcases lt_or_ge (K (code i)).card (R^40) with h | h
      · exact mem_union_right _ (mem_biUnion.mpr ⟨code i,mem_filter.mpr ⟨mem_univ _,h⟩,
          mem_filter.mpr ⟨hi,rfl⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    apply (card_le_card cov).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_left
    apply (card_biUnion_le_card_mul small K (R^40) (fun _ h => (mem_filter.mp h).2.le)).trans
    apply (Nat.mul_le_mul_right _ (card_le_univ small)).trans
    simp only [C,Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hgR.le)).trans_eq (by ring)
  · intro i hi
    obtain ⟨lo,hi'⟩ := bin _ i (mem _ hi)
    have hp := (ht (code i) (mem_filter.mp hi).2).1
    have he : 1/(R:ℝ)^80 ≤ 1/(R:ℝ)^20 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR' (by decide))
    have hb : β i - b i = (Int.fract (β i) - center (code i)) + (center (code i) - t (code i)) := by
      unfold b Int.fract
      ring
    rw [hb]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr lo)]
    linarith [show 2/(R:ℝ)^20 = 2 * (1/(R:ℝ)^20) by ring]
  · intro i hi
    obtain ⟨n,hn,hn',hw⟩ := (ht (code i) (mem_filter.mp hi).2).2
    refine ⟨n,hn,hn',?_⟩
    unfold b
    rw [mul_add]
    exact ((Whole.ofNat n).mul (Whole.ofInt _)).add hw
  · intro i hi
    have hm := (mem_filter.mp hi).2
    refine ⟨K (code i),?_,hm,?_⟩
    · intro j hj
      obtain ⟨hj,hc⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj,by rw [hc]; exact hm⟩
    · intro j hj
      constructor
      · have h := dvd_sub (residue _ _ hj) (residue _ _ (mem _ hi))
        rwa [sub_sub_sub_cancel_right] at h
      · unfold b
        rw [(mem_filter.mp hj).2, add_sub_add_right_eq_sub]
        exact (Whole.ofInt _).sub (Whole.ofInt _)

end BDR.Sharp
