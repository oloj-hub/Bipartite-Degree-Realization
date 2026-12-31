import BDR.Lower.Cuts

/-!
# Reducing the set of cuts in a padded square

On both axes, an anchor and its helpers have enough demand to meet
every nonpadding vertex. In the joint form of the inequalities, the
hardest tests therefore include them all and omit all padding vertices.
-/

namespace BDR.Lower
open Multiset

theorem Gale.of_joint {r c : Bag} (h : r.sum = c.sum)
    (g : ∀ i ≤ r, ∀ j ≤ c, i.sum + j.sum ≤ r.sum + num i * num j) : Gale r c := by
  refine ⟨h, ?_⟩
  intro i j hi hj
  obtain ⟨a, rfl⟩ := Multiset.le_iff_exists_add.mp hj
  specialize g i hi a (le_add_left _ _)
  rw [num_add]
  rw [sum_add] at h
  linarith

theorem mass_mono {s t : Bag} (ht : ∀ x ∈ t, 0 ≤ x) (h : s ≤ t) :
    s.sum ≤ t.sum := by
  obtain ⟨a,rfl⟩ := Multiset.le_iff_exists_add.mp h
  have h' := le_mass (s := a) (z := 0) (fun x hx => ht x (mem_add.mpr (.inr hx)))
  rw [sum_add]
  linarith

theorem no_padding {r c : Bag} {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hr : ∀ x ∈ r, 0 ≤ x) (hc : ∀ x ∈ c, 0 ≤ x)
    (bal : (r + copies m 1).sum = (c + copies n 1).sum)
    (g : ∀ i ≤ r, ∀ j ≤ c, i.sum + j.sum ≤ (r + copies m 1).sum + num i * num j) :
    Gale (r + copies m 1) (c + copies n 1) := by
  apply Gale.of_joint bal
  intro i hi j hj
  obtain ⟨I, a, hI, ha, rfl⟩ := parts hi
  obtain ⟨J, b, hJ, hb, rfl⟩ := parts hj
  obtain ⟨k, hk, hk', rfl⟩ := fromCopies hm ha
  obtain ⟨l, hl, hl', rfl⟩ := fromCopies hn hb
  specialize g I hI J hJ
  simp only [num_add, sum_add, num_copies hk, num_copies hl, mass_copies hk,
    mass_copies hl, mass_copies hm, mass_copies hn] at bal g ⊢
  have i0 := num_nn I
  have j0 := num_nn J
  by_cases h : 1 ≤ num I
  · by_cases h' : 1 ≤ num J
    · linarith [mul_le_mul_of_nonneg_right h hl, mul_le_mul_of_nonneg_left h' hk,
        mul_nonneg hk hl]
    · have e : J = 0 := of_num_zero (by omega)
      subst J
      simp only [num_zero, sum_zero]
      linarith [mass_mono hr hI, mul_le_mul_of_nonneg_right h hl, mul_nonneg hk hl]
  · have e : I = 0 := of_num_zero (by omega)
    subst I
    simp only [num_zero, sum_zero]
    by_cases p : 1 ≤ num J + l
    · linarith [mass_mono hc hJ, mul_le_mul_of_nonneg_left p hk]
    · have z : J = 0 := of_num_zero (by omega)
      subst J
      simp only [num_zero, sum_zero] at *
      linarith [mass_mono hr (zero_le _), mul_nonneg hk hl, show l = 0 by omega,
        show (0 : Bag).sum = 0 from sum_zero]

private theorem enlarge {r c x a : Bag} (ma : ∀ z ∈ r, num c ≤ z)
    (hx : x ≤ r) {b : Bag} (hb : b ≤ c) :
    (x+a).sum - num (x+a) * num b ≤ (r+a).sum - num (r+a)*num b := by
  obtain ⟨d,rfl⟩ := Multiset.le_iff_exists_add.mp hx
  have h := le_mass (s := d) (z := num b) (fun z hz =>
    (num_le hb).trans (ma z (mem_add.mpr (.inr hz))))
  simp only [num_add, sum_add]
  linarith

theorem full_top {r c u v : Bag} {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hr : ∀ x ∈ r, num (c+v) ≤ x) (hc : ∀ x ∈ c, num (r+u) ≤ x)
    (hu : ∀ x ∈ u, 0 ≤ x) (hv : ∀ x ∈ v, 0 ≤ x)
    (bal : (r+u+copies m 1).sum = (c+v+copies n 1).sum)
    (g : ∀ i ≤ u, ∀ j ≤ v,
      (r+i).sum + (c+j).sum ≤ (r+u+copies m 1).sum + num (r+i)*num (c+j)) :
    Gale (r+u+copies m 1) (c+v+copies n 1) := by
  apply no_padding hm hn _ _ bal
  · intro x hx y hy
    obtain ⟨a,i,ha,hi,rfl⟩ := parts hx
    obtain ⟨b,j,hb,hj,rfl⟩ := parts hy
    have h₁ := enlarge (a := i) hr ha hy
    have h₂ := enlarge (a := j) hc hb (add_le_add (le_refl r) hi)
    linarith [g i hi j hj]
  · intro x hx
    exact (mem_add.mp hx).elim (fun t => (num_nn _).trans (hr x t)) (hu x)
  · intro x hx
    exact (mem_add.mp hx).elim (fun t => (num_nn _).trans (hc x t)) (hv x)

end BDR.Lower
