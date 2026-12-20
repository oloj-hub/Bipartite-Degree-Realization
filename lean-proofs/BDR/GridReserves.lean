import BDR.GridSubgroup
import BDR.GridClasses

/-!
# The bounded subgroup of approximate phases

Replace each generator in a short word by an independent entry of
the corresponding class. A large kernel would then put a genuine
phase sum into the forbidden interval. Once the group is small, reserve
one independent realization for each of its elements. Only one of
these realizations is used at a time.
-/

namespace BDR.Sharp
open Finset PhaseGroup
noncomputable section

variable {ι : Type*} {I S : Finset ι} {bad : ι → Finset ι} {res : ι → ℤ}
  {β b : ι → ℝ} {R g : ℕ}

namespace PhaseGroup

def code (g : ℕ) (res : ι → ℤ) (b : ι → ℝ) (i : ι) : Pair g :=
  (res i, b i)

lemma code_eq {i j : ι} (residue : (g : ℤ) ∣ res i - res j) (phase : Whole (b i - b j)) :
    code g res b i = code g res b j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at residue
  rw [whole_iff, AddCircle.coe_sub, sub_eq_zero] at phase
  exact Prod.ext residue phase

lemma code_sum {y : ℝ} (eq : (∑ i ∈ S, code g res b i) = (0,(y : Circle))) :
    (g : ℤ) ∣ ∑ i ∈ S, res i ∧ Whole ((∑ i ∈ S, b i) - y) := by
  constructor
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
    simpa only [Prod.fst_sum, code] using congrArg Prod.fst eq
  · rw [whole_iff, AddCircle.coe_sub, sub_eq_zero]
    have cast : ((∑ i ∈ S, b i : ℝ) : Circle) = ∑ i ∈ S, (b i : Circle) := by
      classical
      clear eq
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih => rw [sum_insert hi, sum_insert hi, AddCircle.coe_add, ih]
    rw [cast]
    simpa only [Prod.snd_sum, code] using congrArg Prod.snd eq

lemma code_period {i : ι} (hg : 0 < g) (hgR : g < R) {d : ℕ}
    (hd : 0 < d) (hdR : d ≤ R^5) (hw : Whole ((d : ℝ)*b i)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ R^6 ∧ k • code g res b i = 0 := by
  refine ⟨g*d, by positivity, ?_, Prod.ext ?_ ?_⟩
  · rw [show (6 : ℕ) = 1+5 from rfl, pow_add, pow_one]
    exact Nat.mul_le_mul hgR.le hdR
  · change (g*d) • (res i : ZMod g) = 0
    rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
  · rw [whole_iff, ← nsmul_eq_mul, AddCircle.coe_nsmul] at hw
    change (g*d) • (b i : Circle) = 0
    rw [mul_smul, hw, smul_zero]

lemma realize {G : Type*} [AddCommGroup G] {A : Finset G} {f : ι → G} {N : ℕ}
    (many : ∀ a ∈ A, ∃ K ⊆ S, N ≤ K.card ∧ ∀ i ∈ K, f i = a)
    (bound : ∀ i, (bad i).card ≤ 21)
    (symm : ∀ i j, i ∈ bad j → j ∈ bad i) (self : ∀ i, i ∈ bad i)
    (w : List G) (mem : ∀ a ∈ w, a ∈ A) (size : 21*w.length ≤ N) :
    ∃ J ⊆ S, Free bad J ∧ J.card = w.length ∧ (∑ i ∈ J, f i) = w.sum := by
  classical
  induction w with
  | nil => exact ⟨∅, by simp, by simp [Free], by simp, by simp⟩
  | cons x xs ih =>
    rw [List.length_cons] at size
    obtain ⟨J, sub, ok, card, total⟩ := ih (fun _ h => mem _ (List.mem_cons_of_mem _ h)) (by omega)
    obtain ⟨K, ks, count, same⟩ := many x (mem x List.mem_cons_self)
    have small := card_biUnion_le_card_mul J bad 21 (fun i _ => bound i)
    obtain ⟨i, hi, avoid⟩ := exists_mem_notMem_of_card_lt_card (show (J.biUnion bad).card < K.card by omega)
    have free (j) (hj : j ∈ J) : i ∉ bad j := fun h => avoid (mem_biUnion.mpr ⟨j,hj,h⟩)
    have fresh : i ∉ J := fun h => free i h (self _)
    refine ⟨insert i J, insert_subset (ks hi) sub, ?_, ?_, ?_⟩
    · intro a ha b hb ne
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact (ne rfl).elim
      · exact free _ hb'
      · exact fun h => free _ ha' (symm _ _ h)
      · exact ok a ha' b hb' ne
    · rw [card_insert_of_notMem fresh, card, List.length_cons]
    · rw [sum_insert fresh, total, same i hi, List.sum_cons]

lemma err_sum {s : Finset ι}
    (close : ∀ i ∈ s, |β i - b i| ≤ 2/(R : ℝ)^20) :
    |(∑ i ∈ s, β i) - (∑ i ∈ s, b i)| ≤ s.card * (2/(R : ℝ)^20) := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ close).trans_eq (nsmul_eq_mul _ _))

lemma target_near {M : ℕ} (hR : 64 ≤ R) (hm : R^4 < M) :
    ∃ t : ℤ, 1/(R : ℝ)^3 ≤ (t : ℝ)/M ∧ (t : ℝ)/M ≤ 2/(R : ℝ)^3 := by
  have hb : 1 ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hb' : 0 < (R : ℝ) := by linarith
  have hm' : (R : ℝ)^4 < (M : ℝ) := by exact_mod_cast hm
  have hp : 0 < (M : ℝ) := by linarith [pow_pos hb' 4]
  let x := (M : ℝ)/(R : ℝ)^3
  have hx : 1 ≤ x := by
    unfold x
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_right₀ hb (show 3 ≤ 4 by decide)).trans hm'.le
  refine ⟨⌈x⌉, ?_, ?_⟩
  · rw [le_div_iff₀ hp, one_div, inv_mul_eq_div]
    exact Int.le_ceil x
  · rw [div_le_iff₀ hp, show 2/(R : ℝ)^3 * M = 2*x by unfold x; ring]
    linarith [Int.ceil_lt_add_one x]

private lemma error_interval {x y r : ℝ} (hr : 64 ≤ r) (lo : 1/r^3 ≤ y)
    (hi : y ≤ 2/r^3) (he : |x-y| ≤ r^11 * (2/r^20)) :
    1/r^40 ≤ x ∧ x ≤ 1/r^2 := by
  have hr' : 1 ≤ r := by linarith
  have hp : 0 < r := by linarith
  have small : r^11 * (2/r^20) ≤ 1/r^4 := by
    field_simp
    linarith [pow_le_pow_right₀ hr' (show 1 ≤ 5 by decide)]
  have left : 1/r^40 ≤ 1/r^4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hr' (by decide))
  have mid : 1/r^4 + 1/r^4 ≤ 1/r^3 := by field_simp; linarith
  have right : 2/r^3 + 1/r^4 ≤ 1/r^2 := by field_simp; nlinarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he.trans small)
  constructor <;> linarith

private lemma bounded (forbidden : PhaseForbidden I bad res β R g)
    (hR : 64 ≤ R) (hg : 0 < g) (hgR : g < R)
    (bound : ∀ i, (bad i).card ≤ 21)
    (symm : ∀ i j, i ∈ bad j → j ∈ bad i) (self : ∀ i, i ∈ bad i)
    (sub : S ⊆ I) (close : ∀ i ∈ S, |β i - b i| ≤ 2/(R : ℝ)^20)
    (rational : ∀ i ∈ S, ∃ d : ℕ, 0 < d ∧ d ≤ R^5 ∧ Whole ((d : ℝ)*b i))
    (frequent : ∀ i ∈ S, ∃ K ⊆ S, R^40 ≤ K.card ∧
       ∀ j ∈ K, (g : ℤ) ∣ res j - res i ∧ Whole (b j - b i)) :
    ∃ H : Finset (Pair g), Closed H ∧ H.card ≤ R^5 ∧
      (∀ i ∈ S, code g res b i ∈ H) ∧
      ∀ x ∈ H, ∃ J ⊆ S, Free bad J ∧ J.card ≤ R^5 ∧ (∑ i ∈ J, code g res b i) = x := by
  classical
  letI : NeZero g := ⟨hg.ne'⟩
  let A := S.image (code g res b)
  have rp : 0 < R := by omega
  have period (x) (hx : x ∈ A) : ∃ d : ℕ, 0 < d ∧ d ≤ R^6 ∧ d • x = 0 := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨d, hd, small, whole⟩ := rational i hi
    exact code_period hg hgR hd small whole
  have many (x) (hx : x ∈ A) : ∃ K ⊆ S, R^40 ≤ K.card ∧ ∀ j ∈ K, code g res b j = x := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨K,hK,size,same⟩ := frequent i hi
    exact ⟨K,hK,size, fun j hj => code_eq (same j hj).1 (same j hj).2⟩
  have access {H : Finset (Pair g)} (words : Words A H) (size : H.card ≤ R^11) (x) (hx : x ∈ H) :
      ∃ J ⊆ S, Free bad J ∧ J.card ≤ H.card ∧ (∑ i ∈ J, code g res b i) = x := by
    obtain ⟨w, hw, eq, len⟩ := words x hx
    have count : 21*w.length ≤ R^40 := calc
      _ ≤ R*R^11 := Nat.mul_le_mul (by omega) (len.le.trans size)
      _ = R^12 := by ring
      _ ≤ _ := Nat.pow_le_pow_right rp (by decide)
    obtain ⟨J,js,free,card,total⟩ := realize many bound symm self w hw count
    exact ⟨J,js,free,card.le.trans len.le,total.trans eq⟩
  have limit (H : Finset (Pair g)) (h : Closed H) (words : Words A H)
      (size : H.card ≤ R^5 * R^6) : H.card ≤ R^5 := by
    by_contra! tooBig
    have hk : R^4 < (kernel H).card := by
      by_contra! small
      exact tooBig.not_ge ((card_bound h).trans ((Nat.mul_le_mul hgR.le small).trans_eq (by ring)))
    obtain ⟨t,lo,hi⟩ := target_near hR hk
    rw [← pow_add] at size
    obtain ⟨J, js, free, card, total⟩ := access words size _ (target h t)
    obtain ⟨div, z, ez⟩ := code_sum total
    let η := (∑ i ∈ J, β i) - z
    have err : |η - t/(↑(kernel H).card : ℝ)| ≤ (R : ℝ)^11 * (2/(R : ℝ)^20) := by
      rw [show η - t/(↑(kernel H).card : ℝ) =
        (∑ i ∈ J, β i) - ∑ i ∈ J, b i by unfold η; linarith]
      exact (err_sum (s := J) (fun i hi => close i (js hi))).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show J.card ≤ R^11 from card.trans size))
          (by positivity))
    have he := error_interval (by exact_mod_cast hR) lo hi err
    exact forbidden J (js.trans sub) free div η ⟨-z, by unfold η; push_cast; ring⟩ he.1 he.2
  obtain ⟨H, closed, words, subset, size⟩ := generate (by positivity : 0 < R^5) period limit
  refine ⟨H,closed,size,fun i hi => subset (mem_image_of_mem _ hi), ?_⟩
  intro x hx
  obtain ⟨J,js,free,card,total⟩ := access words
    (size.trans (Nat.pow_le_pow_right rp (by decide))) x hx
  exact ⟨J,js,free,card.trans size,total⟩

/-- Reserve one realization per group element. Different reservations
may overlap because only one is needed in any completion. -/
private lemma reservations [DecidableEq ι] {H : Finset (Pair g)} (hR : 64 ≤ R)
    (bound : ∀ i, (bad i).card ≤ 21)
    (symm : ∀ i j, i ∈ bad j → j ∈ bad i) (self : ∀ i, i ∈ bad i)
    (size : H.card ≤ R^5)
    (access : ∀ x ∈ H, ∃ J ⊆ S, Free bad J ∧ J.card ≤ R^5 ∧
      (∑ i ∈ J, code g res b i) = x) :
    ∃ K ⊆ S, S.card ≤ K.card + R^11 ∧
      ∀ J ⊆ K, Free bad J → ∀ x ∈ H, ∃ W ⊆ S, W.card ≤ R^5 ∧
        (∑ i ∈ W, code g res b i) = x ∧ Disjoint J W ∧
        Free bad (J ∪ W) := by
  classical
  have select (x) : ∃ W : Finset ι, x ∈ H → W ⊆ S ∧ Free bad W ∧ W.card ≤ R^5 ∧
      (∑ i ∈ W, code g res b i) = x := by
    by_cases h : x ∈ H
    · obtain ⟨W,w⟩ := access x h
      exact ⟨W,fun _ => w⟩
    · exact ⟨∅,fun e => (h e).elim⟩
  choose W hw using select
  let D := (H.biUnion W).biUnion bad
  have few : D.card ≤ R^11 := calc
    _ ≤ (H.biUnion W).card * 21 := card_biUnion_le_card_mul _ _ _ (fun i _ => bound i)
    _ ≤ H.card * R^5 * 21 := Nat.mul_le_mul_right _
      (card_biUnion_le_card_mul _ _ _ (fun x hx => (hw x hx).2.2.1))
    _ ≤ R^5 * R^5 * R := Nat.mul_le_mul (Nat.mul_le_mul_right _ size) (by omega)
    _ = _ := by ring
  refine ⟨S \ D, sdiff_subset, card_le_card_sdiff_add_card.trans (Nat.add_le_add_left few _), ?_⟩
  intro J sub free x hx
  obtain ⟨ws, wf, wc, wt⟩ := hw x hx
  have apart (i) (hi : i ∈ J) (j) (hj : j ∈ W x) : i ∉ bad j :=
    fun c => (mem_sdiff.mp (sub hi)).2
      (mem_biUnion.mpr ⟨j,mem_biUnion.mpr ⟨x,hx,hj⟩,c⟩)
  refine ⟨W x, ws, wc, wt, disjoint_left.mpr (fun i hi hj => apart i hi i hj (self i)), ?_⟩
  intro i hi j hj ne
  rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
  · exact free _ hi _ hj ne
  · exact apart i hi j hj
  · exact fun he => apart j hj i hi (symm _ _ he)
  · exact wf _ hi _ hj ne

private lemma error_scale {r : ℝ} (h : 0 < r) : r^5 * (2/r^20) = 2/r^15 := by
  field_simp

private lemma discard_bound (hR : 64 ≤ R) : R^11 + R^121 ≤ R^122 := by
  have h := Nat.pow_le_pow_right (show 0 < R by omega) (show 11 ≤ 121 by decide)
  have aux := Nat.mul_le_mul_left (R^121) (show 2 ≤ R by omega)
  rw [show (122 : ℕ) = 121 + 1 from rfl, pow_succ R 121]
  omega

end PhaseGroup

/-- A single multiplier and residue correction work on all surviving
entries, including mutually exclusive alternatives. -/
theorem PhaseForbidden.approximation (forbidden : PhaseForbidden I bad res β R g)
    (hR : 64 ≤ R) (hg : 0 < g) (hgR : g < R)
    (bound : ∀ i, (bad i).card ≤ 21)
    (symm : ∀ i j, i ∈ bad j → j ∈ bad i) (self : ∀ i, i ∈ bad i) :
    Nonempty (PhaseApprox I bad res β R g) := by
  classical
  obtain ⟨S, b, sub, disc, close, rational, frequent⟩ :=
    forbidden.classes hR hg hgR bound symm self
  obtain ⟨H, hH, size, mem, access⟩ :=
    bounded forbidden hR hg hgR bound symm self sub close rational frequent
  obtain ⟨K, ks, removed, complete⟩ := reservations hR bound symm self size access
  obtain ⟨h,linear⟩ := PhaseGroup.linear hH hg
  let ℓ := (kernel H).card
  have lp : 0 < ℓ := kernel_pos hH
  have small : ℓ ≤ R^5 := (card_filter_le _ _).trans size
  let ρ (i : ι) : ℝ := ℓ * (β i - b i)
  have rp : 0 < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have total (J : Finset ι) : (∑ i ∈ J, ρ i) / ℓ = (∑ i ∈ J, β i) - (∑ i ∈ J, b i) := by
    unfold ρ
    rw [← mul_sum, sum_sub_distrib, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr lp : (0:ℝ) < ℓ).ne']
  refine ⟨⟨K, ks.trans sub, ?_, ℓ, lp, small, h, ρ, ?_, ?_, ?_, ?_⟩⟩
  · have := discard_bound hR
    omega
  · intro i hi
    have hw := linear (res i) (b i) (mem i (ks hi))
    have hz : Whole 0 := ⟨0, by simp⟩
    convert hz.sub hw using 1
    unfold ρ ℓ
    ring
  · intro i hi
    unfold ρ
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg ℓ : (0:ℝ) ≤ _), ← error_scale rp]
    exact mul_le_mul (by exact_mod_cast small) (close i (ks hi)) (abs_nonneg _) (by positivity)
  · intro J jk free t
    have js := jk.trans ks
    have need := hH.sub (target hH t) (hH.sum (f := code g res b) (fun i hi => mem i (js hi)))
    obtain ⟨W, ws, wc, wt, disj, ok⟩ := complete J jk free _ need
    have eq : (∑ i ∈ J ∪ W, code g res b i) = (0, (((t : ℝ)/ℓ : ℝ) : Circle)) := by
      rw [sum_union disj, wt, add_sub_cancel]
    obtain ⟨dvd, z, ez⟩ := code_sum eq
    refine ⟨J ∪ W, (union_subset js ws).trans sub, ok, dvd, z, ?_⟩
    rw [sum_union disj] at ez
    rw [sum_union disj, add_div, total]
    have step :
        (∑ i ∈ J, β i) + (∑ i ∈ W, β i) -
          ((∑ i ∈ J, β i) - (∑ i ∈ J, b i) + t/(ℓ : ℝ)) - z =
        (∑ i ∈ W, β i) - (∑ i ∈ W, b i) := by linarith
    rw [step, ← error_scale rp]
    exact (err_sum (s := W) (fun i hi => close i (ws hi))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast wc) (by positivity))
  · intro J jk
    obtain ⟨W, wj, card, zero⟩ :=
      small_remainder hH J (code g res b) (fun i hi => mem i (ks (jk hi)))
    have zero' : (∑ i ∈ W, code g res b i) = (0, ((0 : ℝ) : Circle)) := by
      rw [zero, AddCircle.coe_zero]; rfl
    obtain ⟨dvd, whole⟩ := code_sum zero'
    refine ⟨W, wj, card.trans (Nat.add_le_add_left size _), dvd, ?_⟩
    rw [total, sub_sub_cancel]
    rwa [sub_zero] at whole

end
end BDR.Sharp
