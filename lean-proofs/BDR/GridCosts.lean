import BDR.GridRounding
import BDR.GridPhases

/-! # Checking supplies and paying for corrections -/

namespace BDR.Sharp

open Finset

variable {U F : Type*} [Fintype F] [DecidableEq U]
  {L R : F → U} {p N : U → ℕ} {κ : F → ℝ} {e : U → ℤ} {b : U → ℝ}
  {A B C η M : ℝ}

/-- Bounds from the maximum degree and the definition of capacity. -/
structure GridSupplyBounds (L R : F → U) (p N : U → ℕ) (κ : F → ℝ) : Prop where
  degree : ∀ u, gridIncident L R (fun _ => 1) u ≤ 3
  cap : ∀ i u, L i = u ∨ R i = u → κ i ≤ (p u : ℝ) * N u

/-- Integral exchange for a specified correction. -/
def GridTrade (L R : F → U) (p N : U → ℕ) (B : ℝ) (e : U → ℤ) (b : U → ℝ) : Prop :=
  ∃ (z : F → ℤ) (h : U → ℕ), (∀ i, 0 ≤ z i) ∧ (0 < ∑ i, z i) ∧
    ∀ u, h u ≤ N u ∧ gridIncident L R z u = (p u : ℤ) * h u + e u ∧
      4 * B * b u ≤ (p u : ℝ) * h u

/-- The edge which pays for a correction may depend on the vertex. -/
def GridCost (L R : F → U) (κ : F → ℝ) (B η : ℝ) (b : U → ℝ) : Prop :=
  ∀ u, 0 < b u → ∃ i, (L i = u ∨ R i = u) ∧ b u ≤ η * κ i / (10^4 * B)

theorem GridSupplyBounds.upper (s : GridSupplyBounds L R p N κ) {z : F → ℤ}
    (hz : ∀ i, (z i : ℝ) ≤ κ i / 4) (u : U) :
    (gridIncident L R z u : ℝ) ≤ 3 * ((p u : ℝ) * N u) / 4 := by
  have hd : (gridIncident L R (fun _ => 1) u : ℝ) ≤ 3 := by exact_mod_cast s.degree u
  rw [mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (by positivity))
  simp only [gridIncident, Int.cast_sum, Int.cast_add, Int.cast_ite, Int.cast_zero,
    Int.cast_one, Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [add_mul]
  apply add_le_add
  · split
    · rename_i h
      rw [one_mul]
      linarith [hz i, s.cap i u (.inl h)]
    · simp
  · split
    · rename_i h
      rw [one_mul]
      linarith [hz i, s.cap i u (.inr h)]
    · simp

theorem gridIncident_nonneg {z : F → ℤ} (hz : ∀ i, 0 ≤ z i) (u : U) :
    0 ≤ gridIncident L R z u := by
  refine sum_nonneg fun i _ => add_nonneg ?_ ?_ <;> split <;> simp [hz]

theorem gridIncident_edge {z : F → ℤ} (hz : ∀ i, 0 ≤ z i) {u : U} {i : F}
    (hi : L i = u ∨ R i = u) : z i ≤ gridIncident L R z u := by
  unfold gridIncident
  apply le_trans _ (single_le_sum (f := fun j =>
    (if L j = u then z j else 0) + (if R j = u then z j else 0)) ?_ (mem_univ i))
  · rcases hi with h | h <;> simp [h] <;> split <;> simp [hz]
  · intro j _
    apply add_nonneg <;> split <;> simp [hz]

private theorem supply_count {s a : ℤ} {g k : ℕ} {c : ℝ}
    (hg : 0 < g) (hb : 64 ≤ B) (ha : |(a : ℝ)| ≤ c)
    (lo : 8 * B * c ≤ (s : ℝ)) (hi : (s : ℝ) ≤ 3 * ((g : ℝ) * k) / 4)
    (hd : (g : ℤ) ∣ s - a) :
    ∃ h : ℕ, h ≤ k ∧ s = (g : ℤ) * h + a ∧ 4 * B * c ≤ (g : ℝ) * h := by
  obtain ⟨j, hj⟩ := hd
  have hj' : (s : ℝ) - a = (g : ℝ) * j := by exact_mod_cast hj
  have hc := (abs_nonneg _).trans ha
  have hc' := mul_le_mul_of_nonneg_right hb hc
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  have hg' : (0 : ℝ) < g := by positivity
  have hp : (0 : ℝ) ≤ j := by apply nonneg_of_mul_nonneg_right _ hg'; linarith
  have hq : (j : ℝ) ≤ k := by apply le_of_mul_le_mul_left _ hg'; linarith
  have h0 : (0 : ℤ) ≤ j := by exact_mod_cast hp
  have hn : j ≤ (k : ℤ) := by exact_mod_cast hq
  refine ⟨j.toNat, by omega, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg h0, ← hj]
    omega
  · rw [← Int.cast_natCast j.toNat, Int.toNat_of_nonneg h0]
    linarith

theorem trade_from_box (s : GridSupplyBounds L R p N κ)
    (hp : ∀ u, 0 < p u) (hb : 64 ≤ B) (he : ∀ u, |(e u : ℝ)| ≤ b u)
    {z : F → ℤ} (hz : ∀ i, 0 ≤ z i) (ht : 0 < ∑ i, z i)
    (hi : ∀ i, (z i : ℝ) ≤ κ i / 4)
    (lo : ∀ u, 8 * B * b u ≤ (gridIncident L R z u : ℝ))
    (hd : ∀ u, (p u : ℤ) ∣ gridIncident L R z u - e u) :
    GridTrade L R p N B e b := by
  choose h hh using fun u => supply_count (hp u) hb (he u) (lo u) (s.upper hi u) (hd u)
  exact ⟨z,h,hz,ht,hh⟩

variable [Fintype U] {d : F} {σ : U → ℤ}

/-- Absence of a trade with zero correction rules out every
strictly positive homogeneous solution in the quarter-capacity box. -/
theorem no_zero_trade (T : GridTreeData L R p κ B A d σ)
    (s : GridSupplyBounds L R p N κ) (no : ¬ GridTrade L R p N B (fun _ => 0) (fun _ => 0))
    (z : F → ℤ) (hd : ∀ u, (p u : ℤ) ∣ gridIncident L R z u) :
    ¬ ∀ i, 0 < (z i : ℝ) ∧ (z i : ℝ) ≤ κ i / 4 := by
  intro h
  have hz (i) : 0 < z i := by exact_mod_cast (h i).1
  apply no
  refine trade_from_box s T.gain T.big (by simp) (fun i => (hz i).le)
    (sum_pos (fun i _ => hz i) ⟨d,mem_univ d⟩) (fun i => (h i).2) ?_ (by simpa)
  intro u
  rw [mul_zero]
  exact Int.cast_nonneg (gridIncident_nonneg (fun i => (hz i).le) u)

/-- Rounding a prescribed positive phase leaves enough room to
cover every affected vertex and respect the primary supplies. -/
theorem phase_trade (T : GridTreeData L R p κ B A d σ)
    (s : GridSupplyBounds L R p N κ)
    (hC : 0 < C) (hM : 1/(2*C) ≤ M) (hM' : M ≤ 16)
    (hη : 100 * B^28 / A ≤ η) (hη' : η ≤ 1/(64*C))
    (he : ∀ u, |(e u : ℝ)| ≤ b u) (cost : GridCost L R κ B η b)
    (hc : GridCompatible L R p κ (A/B^22) (fun i => η/M * κ i) e) :
    GridTrade L R p N B e b := by
  have hb : 0 < B := by linarith [T.big]
  have ha := T.pos
  have hp : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  have lo : η / 16 ≤ η/M := div_le_div_of_nonneg_left hp.le hm hM'
  have hi : η/M ≤ 1/32 := by
    rw [div_le_iff₀ hm]
    have := (le_div_iff₀ (by positivity : 0 < 64*C)).mp hη'
    have := (div_le_iff₀ (by positivity : 0 < 2*C)).mp hM
    apply le_of_mul_le_mul_left _ hC
    linarith
  obtain ⟨z,hd,hz⟩ := grid_rounding_scales T.big T.ha T.gain T.hcap T.hf T.hu T.hmax
    (ε := B^28/A) (.inr ⟨rfl,rfl⟩) hc
  have h' : B^28 / A ≤ η/100 := by linarith [show 100 * B^28 / A = 100*(B^28/A) by ring]
  have box (i) : η * κ i / 32 ≤ z i ∧ (z i : ℝ) ≤ κ i / 4 := by
    have hk := T.cap_pos i
    obtain ⟨l,u⟩ := abs_le.mp (hz i)
    have hh := mul_le_mul_of_nonneg_right h' hk.le
    have hl := mul_le_mul_of_nonneg_right lo hk.le
    have hu := mul_le_mul_of_nonneg_right hi hk.le
    constructor <;> linarith
  have pos (i) : 0 < z i := by
    have hk := T.cap_pos i
    have hz' : (0:ℝ) < z i := lt_of_lt_of_le (by positivity) (box i).1
    exact_mod_cast hz'
  refine trade_from_box s T.gain T.big he (fun i => (pos i).le)
    (sum_pos (fun i _ => pos i) ⟨d,mem_univ d⟩) (fun i => (box i).2) ?_ hd
  intro u
  rcases lt_or_ge 0 (b u) with h | h
  · obtain ⟨i,hi,hcost⟩ := cost u h
    have hz' : (z i : ℝ) ≤ gridIncident L R z u := by
      exact_mod_cast gridIncident_edge (fun i => (pos i).le) hi
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 10^4*B)).mp hcost
    linarith [(box i).1, mul_pos hb h]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
      (Int.cast_nonneg (gridIncident_nonneg (fun i => (pos i).le) u))

end BDR.Sharp
