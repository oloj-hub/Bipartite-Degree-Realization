import BDR.GridErrorDefs

/-!
# Summing the errors

The estimates hold for individual independent sets first. A weighted
greedy choice then bounds the entire sum using the conflict degree.
The same remaining budget controls any disjoint family of differences.
-/

namespace BDR.Sharp
open Finset
noncomputable section

variable {ι U F : Type*} {I : Finset ι} {bad : ι → Finset ι} {R g : ℕ}
  {res : ι → ℤ} {β : ι → ℝ}

/-- Greedily choose the largest remaining weight. Each choice pays
for at most twenty neighbors and itself. -/
theorem free_weight (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (self : ∀ i, i ∈ bad i) (symm : ∀ i j, i ∈ bad j → j ∈ bad i)
    (bound : ∀ i, (bad i).card ≤ 21) :
    ∃ t ⊆ s, Free bad t ∧ ∑ i ∈ s, w i ≤ 21 * ∑ i ∈ t, w i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp, by simp [Free], by simp⟩
    obtain ⟨x, hx, top⟩ := s.exists_max_image w hs
    have sub : s \ bad x ⊂ s :=
      ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx)).2 (self x)⟩
    obtain ⟨t, ht, free, sum⟩ := ih (s \ bad x) sub
    have away (y) (hy : y ∈ t) := (mem_sdiff.mp (ht hy)).2
    refine ⟨insert x t, insert_subset hx (ht.trans sdiff_subset), ?_, ?_⟩
    · intro i hi j hj ne
      rcases mem_insert.mp hi with ei | hi' <;> rcases mem_insert.mp hj with ej | hj'
      · exact (ne (ei.trans ej.symm)).elim
      · subst i
        exact fun h => away j hj' (symm x j h)
      · subst j
        exact away i hi'
      · exact free i hi' j hj' ne
    · have cost : ∑ i ∈ s ∩ bad x, w i ≤ 21 * w x := by
        calc
          _ ≤ ∑ _i ∈ s ∩ bad x, w x := sum_le_sum fun i hi => top i (mem_inter.mp hi).1
          _ = ((s ∩ bad x).card : ℝ) * w x := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (card_le_card inter_subset_right).trans (bound x)) (hw x)
      rw [sum_insert (fun hm => away x hm (self x))]
      linarith [sum_inter_add_sum_sdiff s (bad x) w]

/-- The first crossing of a threshold has an overshoot at most the
largest summand. -/
private lemma first_crossing {s : Finset ι} {w : ι → ℝ} {c b : ℝ}
    (hc : 0 < c) (hi : ∀ i ∈ s, w i ≤ b) (sum : c ≤ ∑ i ∈ s, w i) :
    ∃ t ⊆ s, c ≤ ∑ i ∈ t, w i ∧ ∑ i ∈ t, w i < c + b := by
  classical
  let A := s.powerset.filter fun t => c ≤ ∑ i ∈ t, w i
  have ne : A.Nonempty := ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), sum⟩⟩
  obtain ⟨t, ht, min⟩ := A.exists_min_image card ne
  obtain ⟨sub, lb⟩ := mem_filter.mp ht
  have sub' := mem_powerset.mp sub
  refine ⟨t, sub', lb, ?_⟩
  rcases t.eq_empty_or_nonempty with rfl | ⟨i, hit⟩
  · simp at lb; linarith
  have lt : ∑ j ∈ t.erase i, w j < c := by
    by_contra! large
    exact (card_erase_lt_of_mem hit).not_ge (min _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub'), large⟩))
  linarith [sum_erase_add _ w hit, hi i (sub' hit)]

private lemma power_gap {x : ℝ} (h : 64 ≤ x) {i j : ℕ} (ij : i < j) :
    64*x^i ≤ x^j := by
  have hx : 1 ≤ x := by linarith
  calc
    _ ≤ x*x^i := by gcongr
    _ = x^(i+1) := by rw [pow_succ']
    _ ≤ x^j := pow_le_pow_right₀ hx ij

private lemma in_interval {x y : ℝ} (hx : 64 ≤ x)
    (h : |y - 1/x^8| ≤ 4/x^15) :
    1/x^40 ≤ y ∧ y ≤ 1/x^2 := by
  have hp : 0 < x := by linarith
  have h1 : 1/x^40 ≤ 1/(2*x^8) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [power_gap hx (by decide : 8 < 40), pow_pos hp 8]
  have h2 : 4/x^15 ≤ 1/(2*x^8) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [power_gap hx (by decide : 8 < 15), pow_pos hp 8]
  have h3 : 2/x^8 ≤ 1/x^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [power_gap hx (by decide : 2 < 8), pow_pos hp 2]
  have h4 : 1/(2*x^8) = (1/x^8)/2 := by ring
  have h5 : 2/x^8 = 2*(1/x^8) := by ring
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor <;> linarith [show 0 < 1/x^8 by positivity]

namespace PhaseApprox
variable (D : PhaseApprox I bad res β R g)
  (hR : 64 ≤ R) (no : PhaseForbidden I bad res β R g)
include hR no

private lemma avoid {J : Finset ι} (sub : J ⊆ D.keep) (free : Free bad J) (t : ℤ)
    (hit : |(∑ i ∈ J, D.ρ i) + t - D.ℓ * (1/(R : ℝ)^8)| ≤ 2/(R : ℝ)^15) : False := by
  obtain ⟨K, hK, fK, div, z, diff⟩ := D.reserve J sub free t
  have hℓ : (1 : ℝ) ≤ D.ℓ := by exact_mod_cast D.pos
  have hp : 0 < (D.ℓ : ℝ) := by linarith
  have near : |((∑ i ∈ J, D.ρ i) + t) / D.ℓ - 1/(R : ℝ)^8| ≤ 2/(R : ℝ)^15 := by
    have e : (∑ i ∈ J, D.ρ i) + t - D.ℓ * (1/(R : ℝ)^8) =
        D.ℓ * (((∑ i ∈ J, D.ρ i) + t) / D.ℓ - 1/(R : ℝ)^8) := by
      rw [mul_sub, mul_div_cancel₀ _ hp.ne']
    rw [e, abs_mul, abs_of_pos hp] at hit
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hℓ) hit
  have h : |((∑ i ∈ K, β i) - z) - 1/(R : ℝ)^8| ≤ 4/(R : ℝ)^15 := by
    have hw := abs_sub_le ((∑ i ∈ K, β i) - z) (((∑ i ∈ J, D.ρ i) + t) / D.ℓ)
      (1/(R : ℝ)^8)
    rw [sub_right_comm (∑ i ∈ K, β i)] at diff
    exact hw.trans ((add_le_add diff near).trans_eq (by ring))
  obtain ⟨hl, hu⟩ := in_interval (by exact_mod_cast hR) h
  exact no K hK fK div _ ⟨-z, by push_cast; ring⟩ hl hu

lemma positive_sum {J : Finset ι} (sub : J ⊆ D.keep) (free : Free bad J) :
    ∑ i ∈ J, D.ρ i < D.ℓ * (1/(R : ℝ)^8) := by
  have hr : 0 < R := by omega
  have hl := D.pos
  by_contra! large
  obtain ⟨K, sk, low, high⟩ := first_crossing (by positivity)
    (fun i hi => (le_abs_self _).trans (D.small i (sub hi))) large
  apply D.avoid hR no (sk.trans sub) (fun i hi j hj => free i (sk hi) j (sk hj)) 0
  rw [Int.cast_zero, add_zero, abs_of_nonneg (sub_nonneg.mpr low)]
  linarith

lemma negative_sum {J : Finset ι} (sub : J ⊆ D.keep) (free : Free bad J) :
    ∑ i ∈ J, -D.ρ i < 1 - D.ℓ * (1/(R : ℝ)^8) := by
  have hr : (64 : ℝ) ≤ R := by exact_mod_cast hR
  have hr' : 0 < (R : ℝ) := by linarith
  have hgap := power_gap hr (by decide : 5 < 8)
  have hl : (D.ℓ : ℝ) ≤ (R : ℝ)^5 := by exact_mod_cast D.bound
  have hp : 0 < 1 - D.ℓ * (1/(R : ℝ)^8) := by
    rw [sub_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith [pow_pos hr' 5]
  by_contra! large
  obtain ⟨K, sk, low, high⟩ := first_crossing hp
    (fun i hi => (neg_le_abs _).trans (D.small i (sub hi))) large
  apply D.avoid hR no (sk.trans sub) (fun i hi j hj => free i (sk hi) j (sk hj)) 1
  rw [sum_neg_distrib] at low high
  rw [Int.cast_one, abs_of_nonpos (by linarith : (∑ i ∈ K, D.ρ i) + 1 -
    D.ℓ * (1/(R : ℝ)^8) ≤ 0)]
  linarith

lemma sum_independent {J : Finset ι} (sub : J ⊆ D.keep) (free : Free bad J) :
    ∑ i ∈ J, |D.ρ i| < 1 := by
  have p := D.positive_sum hR no ((filter_subset (fun i => 0 ≤ D.ρ i) J).trans sub)
    (fun i hi j hj => free i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
  have n := D.negative_sum hR no ((filter_subset (fun i => ¬ 0 ≤ D.ρ i) J).trans sub)
    (fun i hi j hj => free i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
  rw [← sum_filter_add_sum_filter_not J (fun i => 0 ≤ D.ρ i) (fun i => |D.ρ i|)]
  rw [sum_congr rfl (fun i hi => abs_of_nonneg (mem_filter.mp hi).2),
    sum_congr (s₁ := J.filter (fun i => ¬ 0 ≤ D.ρ i)) rfl
      (fun i hi => abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2))]
  linarith

lemma total (self : ∀ i, i ∈ bad i) (symm : ∀ i j, i ∈ bad j → j ∈ bad i)
    (bound : ∀ i, (bad i).card ≤ 21) : ∑ i ∈ D.keep, |D.ρ i| ≤ 21 := by
  obtain ⟨t, ht, free, sum⟩ := free_weight D.keep (fun i => |D.ρ i|) (fun _ => abs_nonneg _)
    self symm bound
  linarith [D.sum_independent hR no ht free]

end PhaseApprox

/-- The common phase and local estimates needed for the transfer. -/
structure ErrorScale (R g : ℕ) (P ξ : ℝ) (σ : U → ℤ) (θ : U → ℝ) : Prop where
  big : 64 ≤ R
  gp : 0 < g
  gb : g < R
  pp : 0 < P
  whole : Whole P
  upper : Whole (P * ξ)
  lower : ∀ n : ℕ, 0 < n → Whole ((n : ℝ) * ξ) → P/(16*R) ≤ n
  sg : ∀ u, σ u = 1 ∨ σ u = -1
  close : ∀ u, ∃ z : ℤ, |σ u * θ u - ξ - z| ≤ 16*R/P^2

variable {P ξ : ℝ} {σ : U → ℤ} {θ : U → ℝ} {ℓ : ℕ} {h d : ℤ}

namespace ErrorScale
variable (S : ErrorScale R g P ξ σ θ) (lp : 0 < ℓ) (lb : ℓ ≤ R^5)
include S lb

private lemma tiny_multiple (hd : |(d : ℝ)| ≤ P/(R : ℝ)^400) :
    64 * (R : ℝ) * (ℓ * (g : ℝ) * |(d : ℝ)|) < P := by
  have hr : (64 : ℝ) ≤ R := by exact_mod_cast S.big
  have hrp : 0 < (R : ℝ) := by linarith
  have hp := S.pp
  have hl : (ℓ : ℝ) ≤ (R : ℝ)^5 := by exact_mod_cast lb
  have hg : (g : ℝ) ≤ R := by exact_mod_cast S.gb.le
  have hgap : 64 * (R : ℝ)^7 < (R : ℝ)^400 := by
    apply lt_of_le_of_lt (power_gap hr (by decide : 7 < 399))
    linarith [power_gap hr (by decide : 399 < 400), pow_pos hrp 399]
  calc
    _ ≤ 64 * (R : ℝ) * ((R : ℝ)^5 * R * (P/(R : ℝ)^400)) := by gcongr
    _ = 64 * (R : ℝ)^7 * P / (R : ℝ)^400 := by ring
    _ < P := (div_lt_iff₀ (by positivity)).mpr (by
      rw [mul_comm P]; exact mul_lt_mul_of_pos_right hgap hp)

include lp

private lemma separated {r : ℝ} (hd : |(d : ℝ)| ≤ P/(R : ℝ)^400)
    (nz : 0 < |(d : ℝ)|)
    (hw : Whole (((ℓ : ℝ)*ξ - h/(g : ℝ)) * d - r)) :
    1 / ((g : ℝ) * P) ≤ |r| := by
  have pp := S.pp
  have gp := S.gp
  have gpos : 0 < (g : ℝ) := by positivity
  have repr : Whole (((ℓ : ℝ)*ξ - h/(g : ℝ)) * d - r) := hw
  have fr : Whole ((g : ℝ) * P * r) := by
    convert ((((Whole.ofNat ℓ).mul (Whole.ofNat g)).mul S.upper).mul (Whole.ofInt d)).sub
      ((((Whole.ofInt h).mul S.whole).mul (Whole.ofInt d)).add
        (((Whole.ofNat g).mul S.whole).mul repr)) using 1
    field_simp
    ring
  by_contra! small
  have small' : |(g : ℝ) * P * r| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (g : ℝ) * P), mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp small
  have rz : r = 0 := (mul_eq_zero.mp (fr.small small')).resolve_left (by positivity)
  rw [rz, sub_zero] at repr
  have signed : Whole ((ℓ : ℝ) * g * d * ξ) := by
    convert ((Whole.ofNat g).mul repr).add ((Whole.ofInt h).mul (Whole.ofInt d)) using 1
    field_simp
    ring
  have ab : (d.natAbs : ℝ) = |(d : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hn : 0 < d.natAbs := by exact_mod_cast (show (0:ℝ) < d.natAbs by rwa [ab])
  have hg : Whole (((ℓ * g * d.natAbs : ℕ) : ℝ) * ξ) := by
    push_cast
    rw [ab]
    rcases le_or_gt 0 (d : ℝ) with hpos|hneg
    · rwa [abs_of_nonneg hpos]
    · rw [abs_of_neg hneg, mul_neg, neg_mul]
      convert (Whole.ofInt 0).sub signed using 1
      simp
  have hlow := S.lower _ (by positivity) hg
  push_cast at hlow
  rw [ab, div_le_iff₀ (by have := S.big; positivity)] at hlow
  linarith [S.tiny_multiple lb hd]

end ErrorScale

/-- Transfer a single local signed error to the common phase. For a pair,
subtract the two local congruences before applying the estimate. -/
theorem ErrorScale.transfer (S : ErrorScale R g P ξ σ θ) (lp : 0 < ℓ) (lb : ℓ ≤ R^5)
    {u : U} {r : ℝ} (nz : 0 < |(d : ℝ)|) (hd : |(d : ℝ)| ≤ P/(R : ℝ)^400)
    (hw : Whole (r - (ℓ * (θ u * d) - h * (↑(σ u * d) : ℝ) / g))) :
    1/(2*(g : ℝ)*P) ≤ |r| ∧
      ∃ ε : ℝ, Whole (((ℓ : ℝ)*ξ - h/(g : ℝ))*d - ε) ∧
        (r < 0 → σ u * ε < 0) ∧ |ε| ≤ 2 * |r| := by
  have pp := S.pp
  have gp := S.gp
  have gpos : 0 < (g : ℝ) := by positivity
  obtain ⟨k, hk⟩ := S.close u
  let gap := (ℓ : ℝ) * d * (σ u * θ u - ξ - k)
  let ε := (σ u : ℝ)*r - gap
  have he : Whole (((ℓ : ℝ)*ξ - h/(g : ℝ))*d - ε) := by
    convert (((Whole.ofNat ℓ).mul (Whole.ofInt d)).mul (Whole.ofInt (-k))).sub
      ((Whole.ofInt (σ u)).mul hw) using 1
    unfold ε gap
    rcases S.sg u with e | e <;> rw [e] <;> push_cast <;> ring
  have sep := S.separated lp lb hd nz he
  have near : |gap| < 1/(4*(g : ℝ)*P) := by
    unfold gap
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ _)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hk (by positivity))
    field_simp
    linarith [S.tiny_multiple lb hd]
  have ss : (σ u : ℝ) * σ u = 1 := by rcases S.sg u with e|e <;> simp [e]
  have sa : |(σ u : ℝ)| = 1 := by rcases S.sg u with e|e <;> simp [e]
  have ga : |ε| ≤ |r| + |gap| := by
    simpa only [abs_mul, sa, one_mul] using abs_sub ((σ u : ℝ) * r) gap
  have q1 : 1/((g : ℝ)*P) = 4 * (1/(4*(g : ℝ)*P)) := by ring
  have q2 : 1/(2*(g : ℝ)*P) = 2 * (1/(4*(g : ℝ)*P)) := by ring
  refine ⟨by linarith [abs_nonneg gap], ε, he, ?_, by linarith [abs_nonneg gap]⟩
  intro hr
  dsimp only [ε]
  rw [mul_sub, ← mul_assoc, ss, one_mul]
  have h' := neg_le_abs ((σ u : ℝ) * gap)
  rw [abs_mul, sa, one_mul] at h'
  rw [abs_of_neg hr] at ga
  linarith [abs_nonneg gap]

private lemma lower_reserve {x y z : ℝ} (hx : 64 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ x)
    (hz : z ≤ x^5) :
    200 * x^28 * y * z + x^5 ≤ x^45 := by
  have hp : 1 ≤ x := by linarith
  calc
    _ ≤ 200 * x^28 * x * x^5 + x^5 := by
      apply add_le_add_left
      exact (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 200*x^28*y)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy' (by positivity)) (by positivity))
    _ = 200 * x^34 + x^5 := by ring
    _ ≤ x^45 := by
      linarith [power_gap hx (by decide : 34 < 35), power_gap hx (by decide : 35 < 45),
        pow_le_pow_right₀ hp (by decide : 5 ≤ 34), pow_pos (by linarith : 0 < x) 34]

namespace PhaseApprox
variable (D : PhaseApprox I bad res β R g)
    {a : ι → ℤ} (hR : 64 ≤ R) (no : PhaseForbidden I bad res β R g)
    (smallNo : SmallForbidden I bad res β R g a P)
include hR no smallNo

/-- A large independent set of small positive errors contains a large
subset with zero representative. Its actual phase contradicts the
original exclusion, at the lower threshold allowed for small costs. -/
theorem positive_sparse (hp : 0 < P) (hg : 0 < g) (hg' : g < R)
    {J : Finset ι} (sub : J ⊆ D.keep) (free : Free bad J)
    (small : ∀ i ∈ J, |(a i : ℝ)| ≤ P/(R : ℝ)^400)
    (positive : ∀ i ∈ J, 1/(2*(g : ℝ)*P) ≤ D.ρ i) :
    J.card ≠ R^45 := by
  intro card
  obtain ⟨K, sk, many, div, rep⟩ := D.zero J sub
  have hr : (64 : ℝ) ≤ R := by exact_mod_cast hR
  have hrp : 0 < (R : ℝ) := by linarith
  have hf : Free bad K := fun i hi j hj => free i (sk hi) j (sk hj)
  have hpℓ : 0 < (D.ℓ : ℝ) := by exact_mod_cast D.pos
  apply smallNo K (sk.trans (sub.trans D.sub)) hf ((card_le_card sk).trans card.le)
    (fun i hi => small i (sk hi)) div ((∑ i ∈ K, D.ρ i) / D.ℓ)
  · convert (Whole.ofInt 0).sub rep using 1
    push_cast; ring
  · have large : 200 * (R : ℝ)^28 * g * D.ℓ ≤ K.card := by
      rw [card] at many
      have bound := lower_reserve hr (Nat.cast_nonneg g)
        (by exact_mod_cast hg'.le) (by exact_mod_cast D.bound : (D.ℓ : ℝ) ≤ (R : ℝ)^5)
      have size : (R : ℝ)^45 ≤ K.card + (R : ℝ)^5 := by exact_mod_cast many
      linarith
    have sum : (K.card : ℝ) * (1/(2*(g : ℝ)*P)) ≤ ∑ i ∈ K, D.ρ i := by
      simpa using sum_le_sum (s := K) (fun i hi => positive i (sk hi))
    rw [le_div_iff₀ hpℓ]
    apply le_trans _ sum
    field_simp
    linarith
  · apply le_trans (b := 1/(R : ℝ)^8)
    · rw [div_le_iff₀ hpℓ, mul_comm]
      exact (D.positive_sum hR no (sk.trans sub) hf).le
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simpa using power_gap hr (by decide : 1 < 8)

end PhaseApprox

/-- One set of discards works for both single entries and arbitrary
disjoint pairs. Each retained entry receives twice its absolute local
error as a budget. -/
theorem grid_small_errors {v : ι → U} {a : ι → ℤ}
    (S : ErrorScale R g P ξ σ θ)
    (self : ∀ i, i ∈ bad i) (symm : ∀ i j, i ∈ bad j → j ∈ bad i)
    (bound : ∀ i, (bad i).card ≤ 21)
    (no : PhaseForbidden I bad (fun i => σ (v i) * a i) (fun i => θ (v i) * a i) R g)
    (smallNo : SmallForbidden I bad (fun i => σ (v i) * a i) (fun i => θ (v i) * a i) R g a P)
    (D : PhaseApprox I bad (fun i => σ (v i) * a i) (fun i => θ (v i) * a i) R g) :
    ∃ (s : Finset ι) (α : ℝ) (w : ι → ℝ), s ⊆ I ∧ I.card ≤ s.card + R^130 ∧
      (∀ i ∈ s, w i ≤ 4/(R : ℝ)^15) ∧ α = D.ℓ * ξ - D.h/(g : ℝ) ∧
      GridSmallErrors v a σ (P/(R : ℝ)^400) s α w := by
  classical
  let X := P/(R : ℝ)^400
  let J := D.keep.filter fun i => 0 < |(a i : ℝ)| ∧ |(a i : ℝ)| ≤ X ∧ 0 < D.ρ i
  let s := D.keep \ J
  have sk : s ⊆ D.keep := sdiff_subset
  have sj : J ⊆ D.keep := filter_subset _ _
  have hr : 64 ≤ R := S.big
  have hr' : 64 ≤ (R : ℝ) := by exact_mod_cast hr
  have hpos : 0 < R := by omega
  have many : J.card < R^50 := by
    by_contra! large
    obtain ⟨K, sub, free, size⟩ := free_weight J (fun _ => 1) (fun _ => by norm_num)
      self symm bound
    simp only [sum_const, nsmul_eq_mul, mul_one] at size
    have size' : J.card ≤ 21 * K.card := by exact_mod_cast size
    have gap : 64 * R^45 ≤ R^50 := by exact_mod_cast power_gap hr' (by decide : 45 < 50)
    obtain ⟨L, subL, card⟩ := exists_subset_card_eq (show R^45 ≤ K.card by omega)
    apply D.positive_sparse hr no smallNo S.pp S.gp S.gb (subL.trans (sub.trans sj))
      (fun i hi j hj => free i (subL hi) j (subL hj)) ?_ ?_ card
    · exact fun i hi => (mem_filter.mp (sub (subL hi))).2.2.1
    · intro i hi
      obtain ⟨hk, nz, hd, hp⟩ := mem_filter.mp (sub (subL hi))
      have ht := (S.transfer D.pos D.bound nz hd (D.approx i hk)).1
      rwa [abs_of_pos hp] at ht
  have size : I.card ≤ s.card + R^130 := by
    have card : s.card = D.keep.card - J.card := card_sdiff_of_subset sj
    have disc := D.discards
    have gap : 64 * R^122 ≤ R^130 := by exact_mod_cast power_gap hr' (by decide : 122 < 130)
    have h := Nat.pow_le_pow_right hpos (by decide : 50 ≤ 122)
    omega
  refine ⟨s, D.ℓ * ξ - D.h/(g : ℝ), (fun i => 2 * |D.ρ i|), sk.trans D.sub, size,
    ?_, rfl, fun _ => by positivity, ?_, ?_, ?_⟩
  · intro i hi
    exact (mul_le_mul_of_nonneg_left (D.small i (sk hi)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring)
  · rw [← mul_sum]
    have tot := (sum_le_sum_of_subset_of_nonneg sk (fun i _ _ => abs_nonneg (D.ρ i))).trans
      (D.total hr no self symm bound)
    linarith
  · intro i hi nz hd
    obtain ⟨low, r, hw, neg, upper⟩ := S.transfer D.pos D.bound nz hd (D.approx i (sk hi))
    have hn : D.ρ i < 0 := by
      have np : ¬ 0 < D.ρ i := fun h => (mem_sdiff.mp hi).2
        (mem_filter.mpr ⟨sk hi, nz, hd, h⟩)
      have pp := S.pp
      have gp := S.gp
      have abs : 0 < |D.ρ i| := lt_of_lt_of_le (by positivity) low
      exact lt_of_le_of_ne (le_of_not_gt np) (abs_pos.mp abs)
    exact ⟨r, hw, neg hn, upper⟩
  · intro i hi j hj hv nz hd
    have pair : Whole (D.ρ i - D.ρ j - (D.ℓ * (θ (v i) * ↑(a i - a j)) -
        D.h * (↑(σ (v i) * (a i - a j)) : ℝ) / g)) := by
      convert (D.approx i (sk hi)).sub (D.approx j (sk hj)) using 1
      rw [hv]
      push_cast
      ring
    obtain ⟨_, r, hw, _, upper⟩ := S.transfer D.pos D.bound
      (by simpa using nz) (by simpa using hd) pair
    exact ⟨r, by simpa using hw, by linarith [abs_sub (D.ρ i) (D.ρ j)]⟩

end
end BDR.Sharp
