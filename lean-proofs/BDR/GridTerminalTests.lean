import BDR.GridTerminal
import BDR.GridStrictSigns

/-! # Applying the three determinant tests to the terminal panels -/

namespace BDR.Sharp
open Finset

variable {n H q T X Y W B : ℕ} {G : MarkedGrid n H q}
  {U F : Type*} [Fintype U] [Fintype F] [DecidableEq U]
  {row lo hi : U → ℕ} {L R : F → U} {p : U → ℕ}
  {κ : F → ℝ} {σ : U → ℤ} {P Q D₀ : ℝ} {d : F}
  {o t v w : U} {θ : U → ℝ}

theorem TerminalEntries.errors {I : Type*} [Fintype I] [DecidableEq I]
    (E : TerminalEntries G row lo hi I) (paid : E.Paid L R κ B)
    (tree : GridTreeData L R p κ B P d σ)
    (fail : GridFailure L R p κ σ B B P Q D₀ o t (Available G row lo hi) θ)
    (hp : (p o : ℝ) = P) :
    ∃ ℓ : ℕ, ℓ ≤ B^5 ∧ ∃ h : ℤ, ∃ s : Finset I, (univ \ s).card ≤ B^130 ∧
      ∃ wt : I → ℝ, GridSmallErrors E.vertex E.value σ (P/(B:ℝ)^400) s
        (ℓ * (σ o * θ o) - h/(univ.gcd p : ℕ)) wt := by
  have big : 0 < (B : ℝ) := by linarith [tree.big]
  obtain ⟨ℓ,_,limit,h,s,sub,loss,wt,errors⟩ :=
    fail.strict_signs tree big le_rfl hp
      (I := univ) (v := E.vertex) (a := E.value) (bad := E.bad)
      (fun _ _ free => E.available free) paid E.bad_self E.bad_symm E.bad_bound
  refine ⟨ℓ,limit,h,s,?_,wt,errors⟩
  rw [card_sdiff_of_subset sub]
  omega

omit [Fintype U] [Fintype F] [DecidableEq U] in
theorem panel_quantity (ht : 10 ≤ T) (X : ℕ) :
    1000 * (2:ℝ)^X ≤ (↑(2^(2*T+X) : ℕ) : ℝ) ∧
    1000 * (2:ℝ)^(T+X) ≤ (↑(2^(2*T+X) : ℕ) : ℝ) := by
  have big : 1000 ≤ (2 : ℝ)^T :=
    le_trans (by norm_num : (1000 : ℝ) ≤ 2^10) (pow_le_pow_right₀ (by norm_num) ht)
  push_cast
  have packet : 1000 * (2:ℝ)^(T+X) ≤ 2^(2*T+X) := by
    rw [show 2*T+X = T+(T+X) by omega, pow_add _ T (T+X)]
    exact mul_le_mul_of_nonneg_right big (by positivity)
  refine ⟨le_trans ?_ packet,packet⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)

variable (tree : GridTreeData L R p κ B P d σ)
  (fail : GridFailure L R p κ σ B B P Q D₀ o t (Available G row lo hi) θ)
  (hp : (p o : ℝ) = P) (ht : 10 ≤ T) (base : (2:ℝ)^T ≤ B)
  (hx : (2 : ℝ)^X ≤ P/(B : ℝ)^410) (hy : (2 : ℝ)^Y ≤ P/(B : ℝ)^410)
  (mx : 10*B^130 ≤ 2^(2*T+X)) (my : 10*B^130 ≤ 2^(2*T+Y))

include tree fail hp ht base hx mx in
theorem one_terminal (one : PanelSigns G row lo hi v T X X) : False := by
  obtain ⟨E,_,_,paid,signs⟩ := one.entries tree base hx hx
  obtain ⟨_,_,_,_,few,_,errors⟩ := E.errors paid tree fail hp
  have big : 2 ≤ (B : ℝ) := by linarith [tree.big]
  have pos : 0 < B := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  exact errors.one_vertex signs (enough_after_discards pos few mx)
    (root_scale_bound big tree.pos hx).1 (panel_quantity ht X).1

include tree fail hp ht base hx hy mx my in
theorem two_terminals (one : PanelSigns G row lo hi v T X Y)
    (tr : PanelTriples G row lo hi w T Y X W)
    (ne : v ≠ w) (hw : 2^W ≤ p w) (incoming : ∃ j, R j = w) : False := by
  obtain ⟨E,paid,signs,pairs⟩ := terminal_pair one tr ne tree base hx hy hw incoming
  obtain ⟨_,_,_,_,few,_,errors⟩ := E.errors paid tree fail hp
  have big : 2 ≤ (B : ℝ) := by linarith [tree.big]
  have pos : 0 < B := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  exact errors.two_vertices signs pairs
    (enough_after_discards pos few mx) (enough_after_discards pos few my)
    (root_scale_bound big tree.pos hy).1 (root_scale_bound big tree.pos hx).1
    (panel_quantity ht X).1 (panel_quantity ht Y).1

include tree fail hp ht base hx hy mx in
theorem packet_terminal (one : PanelSigns G row lo hi v T X Y)
    (diff : GridDifferences σ B ((2:ℝ)^(T+X)) ((2:ℝ)^(T+X)) (Available G row lo hi)) :
    False := by
  obtain ⟨E,_,_,paid,signs⟩ := one.entries tree base hx hy
  obtain ⟨ℓ,limit,h,_,few,_,errors⟩ := E.errors paid tree fail hp
  have big : 2 ≤ (B : ℝ) := by linarith [tree.big]
  have pos : 0 < B := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  have gcdpos : 0 < univ.gcd p := Nat.pos_of_dvd_of_pos
    (Finset.gcd_dvd (mem_univ o)) (Nat.cast_pos (α := ℝ) |>.mp (hp.symm ▸ tree.pos))
  have room : (B : ℝ)^100 * 2^(T+X) ≤ P := by
    rw [pow_add, ← mul_assoc, mul_comm _ ((2:ℝ)^X)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      ((le_div_iff₀ (by positivity)).mp hx)
    refine le_trans (mul_le_mul_of_nonneg_left base (by positivity)) ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  refine errors.reversible_packets signs (enough_after_discards pos few mx)
    (root_scale_bound big tree.pos hy).1 le_rfl (panel_quantity ht X).2
    fail diff tree (one_le_pow₀ (by norm_num)) le_rfl room hp ?_
    (Whole.ofNat ℓ) (Nat.cast_nonneg _) (by exact_mod_cast limit)
    (packet_congruence _ _ _ h gcdpos)
  intro u
  obtain ⟨i,hi,_⟩ := tree.incident_edge u
  exact ⟨i,hi⟩

end BDR.Sharp
