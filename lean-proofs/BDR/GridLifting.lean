import BDR.GridCosts

/-!
# Passing between the tree and its suffix

The supply bounds are inherited by the suffix. An exchange there extends
by zero to all other edges and vertices. The two rounding scales on the
full tree produce the normalized direction whenever zero correction fails.
-/

namespace BDR.Sharp
open Finset

variable {U F U' F' : Type*} [Fintype F] [DecidableEq U]
  {L R : F → U} {p N : U → ℕ} {κ : F → ℝ} {d : F} {σ : U → ℤ} {B A : ℝ}
  {L' R' : F' → U'} {p' : U' → ℕ} {κ' : F' → ℝ} {d' : F'} {σ' : U' → ℤ}

theorem grid_direction [Fintype U] (T : GridTreeData L R p κ B A d σ)
    (s : GridSupplyBounds L R p N κ)
    (no : ¬ GridTrade L R p N B (fun _ => 0) (fun _ => 0)) :
    ∃ θ α m, GridDirection L R p κ B A d θ α m := by
  have hb : 1 ≤ B := by linarith [T.big]
  have ha := T.pos
  have fine : B^28/A ≤ 1/8 := by
    rw [div_le_div_iff₀ ha (by norm_num), one_mul]
    calc
      _ ≤ B^28 * B := by gcongr; linarith [T.big]
      _ = B^29 := by ring
      _ ≤ A := (pow_le_pow_right₀ hb (by decide : 29 ≤ 100)).trans T.ha
  have hz := no_zero_trade T s no
  exact T.direction
    (gridExclusion_of_rounding (by norm_num) T.cap_pos hz fun _ =>
      grid_rounding_scales T.big T.ha T.gain T.hcap T.hf T.hu T.hmax (.inl ⟨rfl,rfl⟩))
    (gridExclusion_of_rounding fine T.cap_pos hz fun _ =>
      grid_rounding_scales T.big T.ha T.gain T.hcap T.hf T.hu T.hmax (.inr ⟨rfl,rfl⟩))

namespace GridSuffix
variable [Fintype F'] [DecidableEq U']
  (S : GridSuffix L R p κ d σ L' R' p' κ' d' σ')
include S

theorem supply (s : GridSupplyBounds L R p N κ) :
    GridSupplyBounds L' R' p' (fun u => N (S.vertex u)) κ' := by
  constructor
  · intro u
    apply le_trans _ (s.degree (S.vertex u))
    unfold gridIncident
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map S.edge))
      (fun i _ _ => by split_ifs <;> norm_num))
    rw [sum_map]
    exact le_of_eq (sum_congr rfl fun i _ => by simp [← S.left, ← S.right])
  · intro i u hu
    rw [S.cap, S.gain]
    apply s.cap
    simpa [← S.left, ← S.right] using hu

theorem lift_trade (e : U → ℤ) (b : U → ℝ)
    (off : ∀ u, (∀ v, S.vertex v ≠ u) → e u = 0 ∧ b u = 0)
    (trade : GridTrade L' R' p' (fun u => N (S.vertex u)) B
      (fun u => e (S.vertex u)) (fun u => b (S.vertex u))) :
    GridTrade L R p N B e b := by
  classical
  obtain ⟨z, h, hz, ht, ok⟩ := trade
  let Z := Function.extend S.edge z (fun _ => 0)
  let H := Function.extend S.vertex h (fun _ => 0)
  have z_in (i) : Z (S.edge i) = z i := S.edge.injective.extend_apply _ _ _
  have h_in (u) : H (S.vertex u) = h u := S.vertex.injective.extend_apply _ _ _
  have z_out (i) (hi : i ∉ univ.map S.edge) : Z i = 0 := by
    exact Function.extend_apply' _ _ _ (by simpa using hi)
  have restricted (u) : gridIncident L R Z u = ∑ i,
      ((if S.vertex (L' i) = u then z i else 0) +
        (if S.vertex (R' i) = u then z i else 0)) := by
    unfold gridIncident
    rw [← sum_subset (subset_univ (univ.map S.edge)) (fun i _ hi => by simp [z_out i hi]),
      sum_map]
    simp only [z_in, S.left, S.right]
  refine ⟨Z, H, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ univ.map S.edge
    · obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      rw [z_in]
      exact hz j
    · rw [z_out i hi]
  · rw [← sum_subset (subset_univ (univ.map S.edge)) (fun i _ => z_out i), sum_map]
    simpa only [z_in] using ht
  · intro u
    rw [restricted]
    by_cases hu : ∃ v, S.vertex v = u
    · obtain ⟨v, rfl⟩ := hu
      simpa only [h_in, gridIncident, S.gain, S.vertex.injective.eq_iff] using ok v
    · have ho : ∀ v, S.vertex v ≠ u := fun v hv => hu ⟨v,hv⟩
      have hv : H u = 0 := Function.extend_apply' _ _ _ hu
      simp [hv, ho, (off u ho).1, (off u ho).2]

end GridSuffix

/-- A common divisor at least as large as the loss would allow a trade
on this single edge, with its least common multiple as amount. -/
theorem grid_gcd_lt {C : ℝ} (s : GridSupplyBounds L R p N κ)
    (no : ¬ GridTrade L R p N B (fun _ => 0) (fun _ => 0))
    (gain : ∀ u, 0 < p u) (i : F) (ne : L i ≠ R i) (hc : 0 < C)
    (loss : (p (L i) : ℝ) * p (R i) ≤ C * κ i) :
    (Nat.gcd (p (L i)) (p (R i)) : ℝ) < C := by
  classical
  by_contra! hg
  apply no
  let a := Nat.lcm (p (L i)) (p (R i))
  have ha : 0 < a := Nat.lcm_pos (gain _) (gain _)
  have upper : (a : ℝ) ≤ κ i := by
    apply le_of_mul_le_mul_left _ hc
    calc
      _ ≤ (Nat.gcd (p (L i)) (p (R i)) : ℝ) * a :=
        mul_le_mul_of_nonneg_right hg (by positivity)
      _ = (p (L i) : ℝ) * p (R i) := by exact_mod_cast Nat.gcd_mul_lcm _ _
      _ ≤ _ := loss
  let z (j : F) : ℤ := if j = i then a else 0
  have step (u) : ∃ k : ℕ, k ≤ N u ∧ gridIncident L R z u = (p u : ℤ) * k := by
    unfold gridIncident
    rw [sum_eq_single i (fun j _ h => by simp [z, h]) (by simp)]
    have cost (mem : L i = u ∨ R i = u) (div : p u ∣ a) :
        ∃ k : ℕ, k ≤ N u ∧ (a : ℤ) = (p u : ℤ) * k := by
      obtain ⟨k, hk⟩ := div
      have limit : a ≤ p u * N u := by exact_mod_cast upper.trans (s.cap i u mem)
      rw [hk] at limit
      exact ⟨k, Nat.le_of_mul_le_mul_left limit (gain u), by exact_mod_cast hk⟩
    by_cases hl : L i = u
    · subst u
      simpa [z, ne.symm] using cost (.inl rfl) (Nat.dvd_lcm_left _ _)
    by_cases hr : R i = u
    · subst u
      simpa [z, ne] using cost (.inr rfl) (Nat.dvd_lcm_right _ _)
    · exact ⟨0, Nat.zero_le _, by simp [hl,hr]⟩
  choose k hk using step
  refine ⟨z, k, ?_, ?_, ?_⟩
  · intro j
    unfold z
    split <;> simp
  · simpa [z] using ha
  · intro u
    exact ⟨(hk u).1, by simpa using (hk u).2, by rw [mul_zero]; positivity⟩

end BDR.Sharp
