import BDR.GridPhases

/-!
# The minimum gain and the anchor

If the anchor coordinate vanishes, its two endpoints have a common
small denominator q. This gives a small representative of q times the
phase at the correction vertex. Propagation from the root rules out
an integral multiple of the root phase, and comparing to the path
minimum gives the lower bound needed to exclude this q.
-/

namespace BDR.Sharp

open Finset
noncomputable section

variable {U F : Type*} {L R : F → U} {p : U → ℕ} {κ : F → ℝ}
  {B C P Q D₀ : ℝ} {d j : F} {θ : U → ℝ} {α : F → ℝ}
  {σ : U → ℤ} {m : ℕ} {v w o : U}

private lemma sign_whole {x y : ℝ} {a : ℤ} (h : a = 1 ∨ a = -1) :
    Whole (x * (a * y)) ↔ Whole (y * x) := by
  constructor
  · intro hw
    convert (Whole.ofInt a).mul hw using 1
    rcases h with rfl | rfl <;> push_cast <;> ring
  · intro hw
    convert (Whole.ofInt a).mul hw using 1
    ring

/-- A small denominator at the root would propagate to every vertex,
forcing the distinguished coordinate to vanish. -/
private lemma root_nonintegral (G : GridGenerator L R p κ B P d θ α m)
    (T : TreeSpan L R p κ B P d) (hP : B^8 ≤ P) {q : ℕ}
    (hq : 0 < q) (hqB : (q : ℝ) < B) : ¬ Whole (θ T.root * q) := by
  intro root
  have hb : 0 < B := by linarith [T.big]
  have short : GridShort κ (P / B^2) α := by
    intro i
    apply le_trans (G.short i)
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact hP
  have all := T.forward (fun u => Whole (θ u * q)) root (by
    intro i hi
    have hz := T.edge_zero G.dual short hqB hq i hi
    have hw : Whole (α i - (θ (L i) + θ (R i))) := G.dual.2 i
    have h0 : Whole 0 := ⟨0, by simp⟩
    convert (h0.sub hi).sub (hw.mul (Whole.ofNat q)) using 1
    rw [hz]
    ring)
  have hz := T.edge_zero G.dual short hqB hq d (all _)
  have hc := G.coord
  have mp := G.pos
  simp only [hz, zero_mul] at hc
  exact (show 0 < (m : ℝ) by positivity).ne hc

private lemma phase_gap {x : ℝ} {a q : ℕ} (ha : 0 < a)
    (hx : Whole (x * a)) (hn : ¬ Whole ((q : ℝ) * x)) (z : ℤ) :
    1/(a : ℝ) ≤ |(q : ℝ)*x - z| := by
  rw [div_le_iff₀ (by positivity)]
  have hw : Whole (((q : ℝ)*x - z) * a) := by
    rw [sub_mul, mul_assoc]
    exact ((Whole.ofNat q).mul hx).sub ((Whole.ofInt z).mul (Whole.ofNat _))
  by_contra! h
  have small := hw.small (by rw [abs_mul, abs_of_pos (show 0 < (a : ℝ) by positivity)]; exact h)
  exact hn ⟨z, sub_eq_zero.mp ((mul_eq_zero.mp small).resolve_right (by positivity))⟩

private lemma scale_path {x y V : ℝ} {q : ℕ} (hb : 64 ≤ B)
    (hv : 0 < V) (hq : 0 < q) (hqB : (q : ℝ) < B)
    (close : ∃ z : ℤ, |x - y - z| < 16/(B^3 * V)) :
    ∃ k : ℤ, |(q : ℝ)*x - q*y - k| < 1/(2*V) := by
  obtain ⟨z, hz⟩ := close
  have hb' : 0 < B := by linarith
  have hq' : 0 < (q : ℝ) := by positivity
  refine ⟨(q : ℤ)*z, ?_⟩
  rw [show (q : ℝ)*x - q*y - ((q*z : ℤ) : ℝ) = q*(x-y-z) by push_cast; ring,
    abs_mul, abs_of_pos hq']
  apply (mul_lt_mul_of_pos_left hz hq').trans_le
  calc
    _ ≤ B * (16/(B^3 * V)) := by gcongr
    _ ≤ 1/(2*V) := by
      field_simp
      nlinarith

private lemma scale_tree {x y : ℝ} {q : ℕ} (hb : 64 ≤ B) (hp : B^8 ≤ P)
    (hq : 0 < q) (hqB : (q : ℝ) < B) (hy : Whole ((q : ℝ)*y))
    (close : ∃ z : ℤ, |x - y - z| < 16*B/P^2) :
    ∃ k : ℤ, |(q : ℝ)*x - k| ≤ B^32/P := by
  obtain ⟨z, hz⟩ := close
  obtain ⟨a, ha⟩ := hy
  have hb' : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hp' : 1 ≤ P := (one_le_pow₀ hb').trans hp
  have hp0 : 0 < P := by linarith
  have hq' : 0 < (q : ℝ) := by positivity
  refine ⟨a + (q : ℤ)*z, ?_⟩
  rw [show (q : ℝ)*x - ((a+q*z : ℤ) : ℝ) = q*(x-y-z) by push_cast; rw [← ha]; ring,
    abs_mul, abs_of_pos hq']
  apply (mul_lt_mul_of_pos_left hz hq').le.trans
  calc
    _ ≤ B * (16*B/P^2) := by gcongr
    _ = 16*B^2/P^2 := by ring
    _ ≤ B*B^2/P^2 := by gcongr; linarith
    _ = B^3/P^2 := by ring
    _ ≤ B^32/P := by
      exact div_le_div₀ (by positivity) (pow_le_pow_right₀ hb' (by decide)) hp0 (by nlinarith)

/-- The path minimum gives the sharper separation 1/Q. -/
private lemma transfer_gap {x y z : ℝ} {a b q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hB : 64 ≤ B) (hq : 0 < q) (hqB : (q : ℝ) < B)
    (hbQ : (b : ℝ) = Q) (hQa : Q ≤ (a : ℝ))
    (hx : Whole (x * a)) (hy : Whole (y * b)) (hn : ¬ Whole ((q : ℝ) * x))
    (xy : ∃ k : ℤ, |x - y - k| < 16/(B^3 * a))
    (zy : ∃ k : ℤ, |z - y - k| < 16/(B^3 * a))
    (k : ℤ) : 1/(2*Q) ≤ |(q : ℝ)*z - k| := by
  have ha' : 0 < (a : ℝ) := by positivity
  have hq' : 0 < Q := hbQ ▸ Nat.cast_pos.mpr hb
  have hh {s : ℝ} (hs : 0 < s) : 1/s = 1/(2*s) + 1/(2*s) := by field_simp; ring
  have ny : ¬ Whole ((q : ℝ)*y) := by
    rintro ⟨u, hu⟩
    obtain ⟨t, ht⟩ := scale_path hB ha' hq hqB xy
    have gap := phase_gap ha hx hn (u+t)
    rw [hu] at ht
    rw [Int.cast_add, ← sub_sub, hh ha'] at gap
    linarith [abs_nonneg ((q : ℝ)*x - u - t)]
  obtain ⟨t, ht⟩ := scale_path hB ha' hq hqB zy
  have gap := phase_gap hb hy ny (k-t)
  rw [hbQ, hh hq', Int.cast_sub] at gap
  have decomp : (q : ℝ)*y - ((k : ℝ) - t) = ((q : ℝ)*z-k) - (q*z-q*y-t) := by ring
  rw [decomp] at gap
  have aux := gap.trans (abs_sub _ _)
  have cmp : 1/(2*(a : ℝ)) ≤ 1/(2*Q) := by gcongr
  linarith

private lemma anchor_mass [Fintype F] (G : GridGenerator L R p κ B P d θ α m)
    (T : TreeSpan L R p κ B P d) (H : GridNormalized κ α B) (hC : 0 < C) (hCB : C ≤ B)
    (loss : (p (L j) : ℝ) * p (R j) ≤ C * κ j) (nz : α j ≠ 0) :
    1/C ≤ κ j * α j ∧ α j * p (L j) * p (R j) < 16*C := by
  have hp := T.gain (L j)
  have hq := T.gain (R j)
  have hκ := T.cap_pos j
  have hb : 0 < B := by linarith
  have le : 1 ≤ |α j * p (L j) * p (R j)| := by
    by_contra! h
    have hz := (G.dual.whole j).small h
    exact mul_ne_zero (mul_ne_zero nz (by positivity)) (by positivity) hz
  have size : |α j * p (L j) * p (R j)| ≤ |κ j * α j| * C := by
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < (p (L j) : ℝ) by positivity),
      abs_of_pos (show 0 < (p (R j) : ℝ) by positivity), mul_assoc,
      abs_mul (κ j), abs_of_pos hκ]
    exact (mul_le_mul_of_nonneg_left loss (abs_nonneg _)).trans_eq (by ring)
  have h₁ : 1/C ≤ |κ j * α j| := (div_le_iff₀ hC).mpr (le.trans size)
  have h₂ : -(κ j * α j) < 1/(2*B) := by
    apply lt_of_le_of_lt (le_max_left _ 0)
    exact (single_le_sum (f := fun i => max (-(κ i * α i)) 0)
      (fun i _ => le_max_right _ _) (mem_univ j)).trans_lt H.negative
  have h₃ : 1/(2*B) ≤ 1/C := by gcongr; linarith
  have hm : |κ j * α j| < 16 :=
    (single_le_sum (f := fun i => |κ i * α i|) (fun _ _ => abs_nonneg _)
      (mem_univ j)).trans_lt H.norm
  refine ⟨?_, (le_abs_self _).trans_lt (size.trans_lt (mul_lt_mul_of_pos_right hm hC))⟩
  rcases le_or_gt 0 (κ j * α j) with pos | neg
  · rwa [abs_of_nonneg pos] at h₁
  · rw [abs_of_neg neg] at h₁
    linarith

private lemma anchor_den {a x y : ℝ} {b r : ℕ} (ha : 0 < a) (hC : 0 < C)
    (hb : 0 < b) (hr : 0 < r) (hp : 0 < P)
    (he : Whole (a - (x+y))) (hy : Whole (y * b)) (hx : Whole (x * r))
    (small : a * P * b < 16*C) :
    P/(16*C) ≤ r := by
  have h : Whole (a * r * b) := by
    convert (((he.mul (Whole.ofNat r)).add hx).mul (Whole.ofNat b)).add
      (hy.mul (Whole.ofNat r)) using 1
    ring
  have h₁ : 1 ≤ a * r * b := by
    by_contra! hlt
    have pos : 0 < a * r * b := by positivity
    exact pos.ne' (h.small (by rwa [abs_of_pos pos]))
  rw [div_le_iff₀ (by positivity)]
  calc
    P = P*1 := by ring
    _ ≤ P*(a*r*b) := mul_le_mul_of_nonneg_left h₁ hp.le
    _ = r*(a*P*b) := by ring
    _ ≤ (r : ℝ)*(16*C) := mul_le_mul_of_nonneg_left small.le (by positivity)

/-- A positive anchor forces a large denominator at the endpoint
where the minimum gain is attained. -/
theorem GridGenerator.anchor [Fintype F] (G : GridGenerator L R p κ B P d θ α m)
    (T : TreeSpan L R p κ B P d) (H : GridNormalized κ α B)
    (sg : ∀ u, σ u = 1 ∨ σ u = -1)
    (hP : B^8 ≤ P) (hC : 0 < C) (hCB : C ≤ B) (hD : 1 ≤ D₀)
    (ho : o = L j ∨ o = R j) (hpo : (p o : ℝ) = P)
    (loss : (p (L j) : ℝ) * p (R j) ≤ C * κ j)
    (gcd : (Nat.gcd (p (L j)) (p (R j)) : ℝ) < C)
    (hw : (p w : ℝ) = Q) (hw' : Q ≤ (p T.root : ℝ))
    (root : ∃ z : ℤ, |σ T.root * θ T.root - σ w * θ w - z| < 16/(B^3 * p T.root))
    (path : ∃ z : ℤ, |σ v * θ v - σ w * θ w - z| < 16/(B^3 * p T.root))
    (tree : ∃ z : ℤ, |σ v * θ v - σ (L j) * θ (L j) - z| < 16*B/P^2)
    (excluded : ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ B*D₀ → ∀ z : ℤ,
      1/(2*Q) ≤ |(r : ℝ)*(σ v * θ v) - z| → |(r : ℝ)*(σ v * θ v) - z| ≤ B^32/P → False) :
    1/(2*C) ≤ ∑ i, κ i * α i ∧ (∑ i, κ i * α i) < 16 ∧
    Whole (P * (σ o * θ o)) ∧
    (∀ r : ℕ, 0 < r → Whole ((r : ℝ) * (σ o * θ o)) → P/(16*C) ≤ r) := by
  have nz : α j ≠ 0 := by
    intro zero
    let q := Nat.gcd (p (L j)) (p (R j))
    have hq : 0 < q := Nat.gcd_pos_of_pos_left _ (T.gain _)
    have hqB : (q : ℝ) < B := gcd.trans_le hCB
    have hqD : (q : ℝ) ≤ B*D₀ :=
      hqB.le.trans (le_mul_of_one_le_right (by linarith) hD)
    have whole (u) : Whole (σ u * θ u * p u) := by
      rw [mul_assoc]
      exact (Whole.ofInt _).mul (G.dual.1 _)
    have wn : ¬ Whole ((q : ℝ)*(σ T.root * θ T.root)) :=
      fun h => root_nonintegral G T hP hq hqB ((sign_whole (sg _)).mp h)
    have anchor : Whole ((q : ℝ)*(σ (L j) * θ (L j))) :=
      (sign_whole (sg _)).mpr (TreeSpan.zero_gcd G.dual zero)
    obtain ⟨k, upper⟩ := scale_tree T.big hP hq hqB anchor tree
    exact excluded q hq hqD k
      (transfer_gap (T.gain _) (T.gain _) T.big hq hqB hw hw' (whole _) (whole _)
        wn root path k) upper
  obtain ⟨h₁, h₂⟩ := anchor_mass G T H hC hCB loss nz
  obtain ⟨low, high⟩ := H.mass hC hCB (mem_univ j) h₁
  refine ⟨low, high, (sign_whole (sg _)).mpr ?_, ?_⟩
  · rw [← hpo]
    exact G.dual.1 _
  intro r hr h
  have hθ := (sign_whole (sg _)).mp h
  have ha : 0 < α j := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h₁) (T.cap_pos _).le
  have he : Whole (α j - (θ (L j) + θ (R j))) := G.dual.2 j
  rcases ho with rfl | rfl
  · rw [hpo] at h₂
    exact anchor_den ha hC (T.gain _) hr T.pos he (G.dual.1 _) hθ h₂
  · rw [add_comm] at he
    rw [mul_right_comm, hpo] at h₂
    exact anchor_den ha hC (T.gain _) hr T.pos he (G.dual.1 _) hθ h₂

end
end BDR.Sharp
