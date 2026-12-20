import BDR.GridOrdering
import BDR.GridSample

/-! # Simultaneous choices over many superblocks

A short code fixes the shape and the numerical thresholds shared by
all vertices. Only local primary types need to be retained during the
ordering, together with the colors passed up each edge.
-/
open Finset
namespace BDR.Sharp.Ordering

variable {T L s : ℕ} {S : Finset ℕ}

set_option exponentiation.threshold 4096 in
theorem short_codes (ht : 4096 ≤ T) : T^96 ≤ 2^T := by
  induction T,ht using Nat.le_induction with
  | base =>
    change (2^12:ℕ)^96 ≤ 2^4096
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  | succ t ht ih =>
    have step : 256*(t+1) ≤ 257*t := by omega
    have h := Nat.pow_le_pow_left step 96
    rw [Nat.mul_pow,Nat.mul_pow] at h
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 256^96)
    refine h.trans ?_
    calc
      257^96*t^96 ≤ (256^96 * 2) * 2^t := Nat.mul_le_mul (by decide) ih
      _ = _ := by rw [Nat.pow_succ]; ring

theorem same_code (ht : 4096 ≤ T) (many : 2^(9*T) < S.card)
    (code : ℕ → Fin 24 → Fin (T^4)) :
    ∃ a ∈ S, ∃ B : Finset ℕ, B ⊆ S ∧ 2^(8*T) < B.card ∧ ∀ b ∈ B, code b = code a := by
  classical
  have size : (univ : Finset (Fin 24 → Fin (T^4))).card * 2^(8*T) < S.card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← Nat.pow_mul]
    rw [show 9*T = T+8*T by omega, Nat.pow_add] at many
    exact (Nat.mul_le_mul_right _ (short_codes ht)).trans_lt many
  obtain ⟨c,_,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun x _ => mem_univ (code x)) size
  obtain ⟨a,ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hc)
  exact ⟨a,(mem_filter.mp ha).1,_,filter_subset _ _,hc,
    fun b hb => (mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm⟩

abbrev PrimaryTag (T : ℕ) := Fin (T^5) × Fin (T^3+2) × Fin (T^3+2)

theorem order_many (ht : 4096 ≤ T) (many : 2^(8*T) < S.card) (hL : L ≤ 10*T+1)
    (hs : s ≤ 2*T) (tag : ℕ → ℕ → PrimaryTag T) (par : ℕ → ℕ)
    (before : ℕ → ℕ → Bool) (A : ℕ → ℕ → Finset ℕ) (hp : ∀ i < L, par i ≤ i)
    (hp' : ∀ i < L, 0 < i → par i < i)
    (height : ∀ r ∈ S, s ≤ ((range L).biUnion fun i => A i r).card) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑(range L) ∧
      (∀ i < L, f i ∈ S ∧ Link par tag before i (f i) (f (par i))) ∧
      s ≤ 4 * ((range L).biUnion fun i => A i (f i)).card := by
  have size : 2*(L*(2*L*(Fintype.card (PrimaryTag T) * 2^s))) < S.card := by
    simp only [PrimaryTag,Fintype.card_prod,Fintype.card_fin]
    have l : L ≤ 11*T := by omega
    have u : T^3+2 ≤ 2*T^3 := by have := Nat.le_self_pow (by decide : 3 ≠ 0) T; omega
    calc
      _ ≤ 2*(11*T*(2*(11*T)*(T^5*(2*T^3*(2*T^3))*2^s))) := by gcongr
      _ = (1936*T^13)*2^s := by ring
      _ ≤ (T^83*T^13)*2^s := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          ((show 1936 ≤ T by omega).trans (Nat.le_self_pow (by decide) T)))
      _ ≤ 2^T*2^s := by rw [← Nat.pow_add]; exact Nat.mul_le_mul_right _ (short_codes ht)
      _ ≤ 2^(8*T) := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ < S.card := many
  obtain ⟨m,hm⟩ := exists_nat_subset_range (S.biUnion fun r => (range L).biUnion fun i => A i r)
  let c (x : ℕ) : Fin (m+1) := ⟨x%(m+1),Nat.mod_lt _ (by omega)⟩
  have full (r : ℕ) (hr : r ∈ S) :
      s ≤ ((range L).biUnion fun i => (A i r).image c).card := by
    rw [← biUnion_image, card_image_of_injOn]
    · exact height _ hr
    intro x hx y hy he
    have a := mem_range.mp (hm (mem_biUnion.mpr ⟨_,hr,hx⟩))
    have b := mem_range.mp (hm (mem_biUnion.mpr ⟨_,hr,hy⟩))
    replace he := congrArg Fin.val he
    change x%(m+1) = y%(m+1) at he
    rwa [Nat.mod_eq_of_lt (by omega : x < m+1),Nat.mod_eq_of_lt (by omega : y < m+1)] at he
  obtain ⟨f,j,h,k⟩ := order_colors tag par before (fun i r => (A i r).image c) hp hp' size full
  rw [← biUnion_image] at k
  exact ⟨f,j,h,k.trans (Nat.mul_le_mul_left _ card_image_le)⟩

end BDR.Sharp.Ordering
