import BDR.GridFailure
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The additional family of corrections

Classify each total by its residue and the position of its phase in
a partition of the unit interval. Two totals in one class give a small
positive phase difference at the anchor. If it were too large, their
correction would contradict the cost exclusion. The resulting stronger
bound transfers to the vertex of the two sequences.
-/

namespace BDR.Sharp

open Finset
noncomputable section

variable {U F : Type*} [Fintype U] [Fintype F]
  {L R : F → U} {p : U → ℕ} {κ : F → ℝ}
  {B C P Q D₀ X : ℝ} {d : F} {θ : U → ℝ} {σ : U → ℤ} {v o : U}
  {available : (U → ℤ) → (U → ℝ) → Prop}

private theorem close_residue {g : ℕ} {S : Finset ℤ}
    (hg : 0 < g) (hgC : (g : ℝ) < C) (hC : 64 ≤ C)
    (many : 2100*C^2 < (S.card : ℝ)) (ξ : ℝ) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (g : ℤ) ∣ a-b ∧
      ∃ z : ℤ, 0 ≤ ((a-b : ℤ) : ℝ)*ξ - z ∧ ((a-b : ℤ) : ℝ)*ξ - z < 1/(128*C) := by
  have hc : 0 < C := by linarith
  let D := Ico (0 : ℤ) (g : ℤ) ×ˢ range ⌈128*C⌉₊
  have hD : D.card < S.card := by
    simp only [D, card_product, Int.card_Ico, sub_zero, Int.toNat_natCast, card_range]
    have bound : (g : ℝ) * (⌈128*C⌉₊ : ℝ) < (S.card : ℝ) := by
      apply lt_trans _ many
      calc
        _ ≤ C*(128*C+1) := mul_le_mul hgC.le
          (Nat.ceil_lt_add_one (by positivity)).le (by positivity) hc.le
        _ < 2100*C^2 := by nlinarith
    exact_mod_cast bound
  let f (a : ℤ) := Int.fract ((a : ℝ)*ξ)
  let tag (a : ℤ) := (a % (g : ℤ), ⌊f a * (128*C)⌋₊)
  have inD (a : ℤ) (_ : a ∈ S) : tag a ∈ D := by
    have hn : 0 < (g : ℤ) := by positivity
    have hf : 0 ≤ f a := Int.fract_nonneg _
    refine mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hn.ne',
      Int.emod_lt_of_pos _ hn⟩, mem_range.mpr ?_⟩
    apply (Nat.floor_lt (show 0 ≤ f a * (128*C) by positivity)).mpr
    exact (mul_lt_of_lt_one_left (by positivity) (Int.fract_lt_one _)).trans_le (Nat.le_ceil _)
  obtain ⟨a,ha,b,hb,hne,eq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (f := tag) hD inD
  have oriented : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ tag a = tag b ∧ f b ≤ f a := by
    rcases le_total (f b) (f a) with h | h
    · exact ⟨a,ha,b,hb,hne,eq,h⟩
    · exact ⟨b,hb,a,ha,hne.symm,eq.symm,h⟩
  obtain ⟨u,hu,t,ht,hne',eq',ord⟩ := oriented
  have modEq : t ≡ u [ZMOD (g : ℤ)] := (Prod.mk.inj eq').1.symm
  have same : ⌊f u * (128*C)⌋₊ = ⌊f t * (128*C)⌋₊ := (Prod.mk.inj eq').2
  refine ⟨u,hu,t,ht,hne',Int.modEq_iff_dvd.mp modEq,⌊(u : ℝ)*ξ⌋ - ⌊(t : ℝ)*ξ⌋, ?_⟩
  have diff : ((u-t : ℤ) : ℝ)*ξ - ((⌊(u : ℝ)*ξ⌋ - ⌊(t : ℝ)*ξ⌋ : ℤ) : ℝ) =
      f u - f t := by simp only [f, Int.fract, Int.cast_sub]; ring
  rw [diff]
  refine ⟨sub_nonneg.mpr ord, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  have h₁ := Nat.lt_floor_add_one (f u*(128*C))
  rw [same] at h₁
  have hf : 0 ≤ f t := Int.fract_nonneg _
  have h₂ := Nat.floor_le (show 0 ≤ f t*(128*C) by positivity)
  linarith

private theorem size_bounds (hb : 64 ≤ B) (hc : 0 < C) (hcb : C ≤ B)
    (hx : 1 ≤ X) (large : B^100 * X ≤ P) :
    X < P/(16*C) ∧ 1/(2*P) ≤ 1/(128*C) ∧
    16*B/P^2*X ≤ 1/(2*P) ∧ 100*X ≤ P := by
  have hb' : 1 ≤ B := by linarith
  have hx' : 0 < X := by linarith
  have span : 64*B*X ≤ P := by
    calc
      _ ≤ B^2*X := by rw [sq]; gcongr
      _ ≤ B^100*X := by gcongr; norm_num
      _ ≤ P := large
  have far : 64*B ≤ P := (le_mul_of_one_le_right (by linarith) hx).trans span
  have hp : 0 < P := by linarith
  refine ⟨(lt_div_iff₀ (by positivity)).mpr ?_, ?_, ?_, ?_⟩
  · apply lt_of_lt_of_le _ span
    rw [mul_comm X]
    exact mul_lt_mul_of_pos_right (by linarith) hx'
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · field_simp
    linarith
  · exact (mul_le_mul_of_nonneg_right (by linarith : 100 ≤ 64*B) hx'.le).trans span

private lemma natAbs_real (q : ℤ) : (q.natAbs : ℝ) = |(q : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private lemma phase_positive {ξ : ℝ} {q z : ℤ} {a : ℕ}
    (hp : 0 < P) (ha : (a : ℝ) = P) (limit : X < P/(16*C))
    (hq : q ≠ 0) (hqX : |(q : ℝ)| ≤ X)
    (upper : Whole (P*ξ)) (lower : ∀ r : ℕ, 0 < r → Whole ((r : ℝ)*ξ) → P/(16*C) ≤ r)
    (hn : 0 ≤ (q : ℝ)*ξ-z) : 1/P ≤ (q : ℝ)*ξ-z := by
  have pos : 0 < (q : ℝ)*ξ-z := by
    by_contra! hn'
    have eq := sub_eq_zero.mp (le_antisymm hn' hn)
    have whole : Whole ((q.natAbs : ℝ)*ξ) := by
      rcases Int.natAbs_eq q with h | h
      · rw [h, Int.cast_natCast] at eq
        exact ⟨z, eq⟩
      · rw [h, Int.cast_neg, Int.cast_natCast, neg_mul] at eq
        exact ⟨-z, by rw [Int.cast_neg]; linarith⟩
    have := lower q.natAbs (Int.natAbs_pos.mpr hq) whole
    rw [natAbs_real] at this
    linarith
  have hP : Whole P := ha ▸ Whole.ofNat a
  have integ : Whole (((q : ℝ)*ξ-z)*P) := by
    rw [sub_mul, mul_assoc, mul_comm ξ]
    exact ((Whole.ofInt q).mul upper).sub ((Whole.ofInt z).mul hP)
  rw [div_le_iff₀ hp]
  by_contra! hsmall
  have h₁ := mul_pos pos hp
  exact h₁.ne' (integ.small (by rwa [abs_of_pos h₁]))

private lemma cost_of_bound (T : GridTreeData L R p κ B P d σ)
    (incident : ∀ u, ∃ i, L i = u ∨ R i = u)
    {η : ℝ} {b : U → ℝ} (hb : ∀ u, b u ≤ X)
    (hx : 100*X ≤ P) (high : 100*B^28/P ≤ η) : GridCost L R κ B η b := by
  have hp := T.pos
  have big := T.big
  have hb' : 1 ≤ B := by linarith
  have hB : 0 < B := by linarith
  intro u _
  obtain ⟨i, hi⟩ := incident u
  have hκ := T.cap_pos i
  refine ⟨i, hi, ?_⟩
  apply (hb u).trans
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (100*X)*(100*B) := by ring
    _ ≤ P*(100*B) := by gcongr
    _ = 100*B^2/P * (P^2/B) := by field_simp
    _ ≤ 100*B^28/P * κ i := by
      apply mul_le_mul _ ((div_le_iff₀ hB).mpr (by rw [mul_comm]; exact T.hcap i))
        (by positivity) (by positivity)
      gcongr
      norm_num
    _ ≤ η * κ i := by gcongr

private lemma correction_close
    (sg : ∀ u, σ u = 1 ∨ σ u = -1)
    (close : ∀ u, ∃ z : ℤ, |σ u * θ u - σ o * θ o - z| < 16*B/P^2)
    (hb : 0 < B) (err : 16*B/P^2*X ≤ 1/(2*P))
    {q : ℤ} {e : U → ℤ} (he : (∑ u, σ u*e u) = q)
    (hx : (∑ u, |(e u : ℝ)|) ≤ X) :
    ∃ k : ℤ, |(∑ u, θ u*e u) - (q : ℝ)*(σ o * θ o) - k| ≤ 1/(2*P) := by
  choose z hz using close
  refine ⟨∑ u, σ u*e u*z u, ?_⟩
  rw [← he]
  push_cast
  rw [sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ err
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 16*B/P^2))
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  have hu := mul_le_mul_of_nonneg_right (hz u).le (abs_nonneg (σ u * (e u : ℝ)))
  have eq : θ u * e u - σ u * (e u : ℝ) * (σ o * θ o) - σ u * (e u : ℝ) * z u =
      (σ u * θ u - σ o * θ o - z u) * (σ u * (e u : ℝ)) := by
    rcases sg u with h | h <;> rw [h] <;> push_cast <;> ring
  rw [eq, abs_mul]
  refine hu.trans_eq ?_
  rcases sg u with h | h <;> simp [h]

/-- Matching residue classes give a small phase at the anchor. The
diameter of this family may exceed the sequence parameter D₀. -/
theorem GridFailure.phase_difference {W : ℝ}
    (fail : GridFailure L R p κ σ B C P Q D₀ o v available θ)
    (hdiff : GridDifferences σ C W X available)
    (T : GridTreeData L R p κ B P d σ)
    (hC : 64 ≤ C) (hCB : C ≤ B) (hX : 1 ≤ X) (hWX : W ≤ X)
    (hP : B^100*X ≤ P) (hp : (p o : ℝ) = P)
    (incident : ∀ u, ∃ i, L i = u ∨ R i = u) :
    ∃ q : ℤ, q ≠ 0 ∧ |(q : ℝ)| ≤ W ∧ ((univ.gcd p : ℕ) : ℤ) ∣ q ∧
      ∃ z : ℤ, 1/P ≤ (q : ℝ)*(σ o * θ o) - z ∧
        (q : ℝ)*(σ o * θ o) - z ≤ 10^4*B^28/P := by
  have hc : 0 < C := by linarith
  have hb : 0 < B := by linarith
  have hp' := T.pos
  obtain ⟨limit, tiny, err, small⟩ := size_bounds T.big hc hCB hX hP
  obtain ⟨S, many, width, corr⟩ := hdiff
  have hg : 0 < univ.gcd p := Nat.pos_of_dvd_of_pos (gcd_dvd (mem_univ o)) (T.gain o)
  obtain ⟨a,ha,b,hb',ne,dvd,z,nonneg,upper⟩ :=
    close_residue hg fail.gcd hC many (σ o * θ o)
  have hq : |((a-b : ℤ) : ℝ)| ≤ W := by simpa only [Int.cast_sub] using width a ha b hb'
  have lower := phase_positive hp' hp limit (sub_ne_zero.mpr ne)
    (hq.trans hWX) fail.upper fail.lower nonneg
  refine ⟨a-b, sub_ne_zero.mpr ne, hq, dvd, z, lower, ?_⟩
  by_contra! high
  obtain ⟨e, cost, avail, alt, sum, bound⟩ := corr a ha b hb'
  obtain ⟨k, hk⟩ := correction_close T.sg fail.close hb err alt sum
  let η := (∑ u, θ u * e u) - k - z
  obtain ⟨hlo, hhi⟩ := abs_le.mp hk
  have hl : 100*B^28/P ≤ η := by
    have margin : 100*B^28/P + 1/(2*P) ≤ 10^4*B^28/P := by
      field_simp
      linarith [one_le_pow₀ (show 1 ≤ B by linarith) (n := 28)]
    unfold η
    linarith
  have hu : η ≤ 1/(64*C) := by
    have hh : 1/(128*C) + 1/(128*C) = 1/(64*C) := by field_simp; ring
    unfold η
    linarith
  apply fail.blocked e cost avail (by rwa [alt]) η _ hl hu (cost_of_bound T incident bound small hl)
  exact ⟨-k-z, by unfold η; push_cast; ring⟩

/-- Transfer the phase estimate to the sequence vertex. Here we use
the sharper diameter bound D₀ to meet the small-multiple exclusion. -/
theorem GridFailure.contradiction
    (fail : GridFailure L R p κ σ B C P Q D₀ o v available θ)
    (hdiff : GridDifferences σ C D₀ X available)
    (T : GridTreeData L R p κ B P d σ)
    (hC : 64 ≤ C) (hCB : C ≤ B) (hD : 1 ≤ D₀) (hDX : D₀ ≤ X)
    (hP : B^100*X ≤ P) (hp : (p o : ℝ) = P) (hPQ : P ≤ Q)
    (incident : ∀ u, ∃ i, L i = u ∨ R i = u) : False := by
  have hc : 0 < C := by linarith
  have hb : 1 ≤ B := by linarith
  have hp' := T.pos
  obtain ⟨q, ne, bound, _, z, lo, hi⟩ :=
    fail.phase_difference hdiff T hC hCB (hD.trans hDX) hDX hP hp incident
  obtain ⟨k, hk⟩ := fail.close v
  obtain ⟨_, _, err, _⟩ := size_bounds T.big hc hCB (hD.trans hDX) hP
  have delta : |(σ v * θ v - σ o * θ o - k) * (q : ℝ)| ≤ 1/(2*P) := by
    rw [abs_mul]
    exact (mul_le_mul hk.le (bound.trans hDX) (abs_nonneg _) (by positivity)).trans err
  have split : (q : ℝ)*(σ v * θ v) - ((z+q*k : ℤ) : ℝ) =
      ((q : ℝ)*(σ o * θ o) - z) + (σ v * θ v - σ o * θ o - k) * q := by
    push_cast
    ring
  have low : 1/(2*Q) ≤ (q : ℝ)*(σ v * θ v) - ((z+q*k : ℤ) : ℝ) := by
    have aux : 1/(2*Q) ≤ 1/(2*P) := by gcongr
    have hh : 1/P = 1/(2*P) + 1/(2*P) := by field_simp; ring
    linarith [(abs_le.mp delta).1]
  have high : (q : ℝ)*(σ v * θ v) - ((z+q*k : ℤ) : ℝ) ≤ B^32/P := by
    have aux : 10^4*B^28/P + 1/(2*P) ≤ B^32/P := by
      have h₁ : (10^4 : ℝ) + 1 ≤ B^4 := by
        exact (show (10^4 : ℝ) + 1 ≤ 64^4 by norm_num).trans
          (pow_le_pow_left₀ (by norm_num) T.big _)
      have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ B^28)
      rw [← pow_add, show (28+4 : ℕ) = 32 from rfl] at h₂
      field_simp
      linarith [one_le_pow₀ hb (n := 28)]
    linarith [(abs_le.mp delta).2]
  have hr : (q.natAbs : ℝ) ≤ B*D₀ := by
    rw [natAbs_real]
    exact bound.trans (le_mul_of_one_le_left (by linarith) hb)
  have hpos : 0 < Q := hp'.trans_le hPQ
  have habs : |(q : ℝ)*(σ v * θ v) - ((z+q*k : ℤ) : ℝ)| =
      (q : ℝ)*(σ v * θ v) - ((z+q*k : ℤ) : ℝ) :=
    abs_of_nonneg (le_trans (by positivity) low)
  let a := z + q*k
  have same : ∃ t : ℤ, |(q.natAbs : ℝ)*(σ v * θ v) - t| =
      |(q : ℝ)*(σ v * θ v) - a| := by
    rcases Int.natAbs_eq q with h | h
    · have he : (q : ℝ) = q.natAbs := by
        simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) h
      exact ⟨a, by rw [he]⟩
    · refine ⟨-a, ?_⟩
      have he : (q : ℝ) = -(q.natAbs : ℝ) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) h
      rw [he, Int.cast_neg, ← abs_neg (-(q.natAbs : ℝ) * _ - _)]
      congr 1
      ring
  obtain ⟨t, ht⟩ := same
  rw [show a = z + q*k from rfl, habs] at ht
  exact fail.excluded _ (Int.natAbs_pos.mpr ne) hr t (low.trans ht.ge) (ht.le.trans high)

end
end BDR.Sharp
