import BDR.GridOrder
import BDR.GridColors

/-! Simultaneous ordering with a joint requirement on distinct heights.
A state records the primary type together with the set of colors in the
subtree. The coloring is common to all representatives. -/
open Finset
namespace BDR.Sharp.Ordering
variable {σ β : Type} [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β]

private inductive Carries {s : ℕ} (L : ℕ) (par : ℕ → ℕ)
    (A : ℕ → Finset (Fin s)) : ℕ → Fin s → Prop where
  | here {i c} : c ∈ A i → Carries L par A i c
  | descendant {i j c} : par j = i → i < j → j < L → Carries L par A j c → Carries L par A i c

private theorem root {s L : ℕ} {par : ℕ → ℕ} {A : ℕ → Finset (Fin s)}
    (hp : ∀ i < L, 0 < i → par i < i) {c : Fin s} (i : ℕ) (hi : i < L)
    (h : Carries L par A i c) : Carries L par A 0 c := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases e : i = 0
    · exact e ▸ h
    have lt := hp i hi (Nat.pos_of_ne_zero e)
    exact ih _ lt (lt.trans hi) (.descendant rfl lt hi h)

private theorem covered {s L : ℕ} {par : ℕ → ℕ} {A : ℕ → ℕ → Finset (Fin s)}
    (f : ℕ → ℕ) (c : Fin s)
    (pass : ∀ i < L, Carries L par (fun k => A k (f (par i))) i c →
      Carries L par (fun k => A k (f i)) i c)
    {i : ℕ} (hi : i < L) (h : Carries L par (fun k => A k (f i)) i c) :
    ∃ j < L, c ∈ A j (f j) := by
  classical
  let F := (range L).filter fun j => Carries L par (fun k => A k (f j)) j c
  have ne : F.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,h⟩⟩
  obtain ⟨mem,has⟩ := mem_filter.mp (F.max'_mem ne)
  cases has with
  | here here => exact ⟨_, mem_range.mp mem,here⟩
  | @descendant j k _ eq lt hk next =>
    have hit : k ∈ F := mem_filter.mpr ⟨mem_range.mpr hk,pass _ hk (by rw [eq]; exact next)⟩
    exact (lt.not_ge (le_max' _ k hit)).elim

/-- Given successful labelings in many representatives, realize the test
with distinct representatives. Vertex conditions are preserved by staying
in S. Edge conditions use the label equality in Link. -/
theorem order_colors {S : Finset ℕ} {L s : ℕ}
    (tag : ℕ → ℕ → σ) (par : ℕ → ℕ) (before : ℕ → ℕ → Bool)
    (A : ℕ → ℕ → Finset β) (hp : ∀ i < L, par i ≤ i)
    (hp' : ∀ i < L, 0 < i → par i < i)
    (many : 2*(L*(2*L*(Fintype.card σ * 2^s))) < S.card)
    (height : ∀ r ∈ S, s ≤ ((range L).biUnion fun i => A i r).card) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑(range L) ∧
      (∀ i < L, f i ∈ S ∧ Link par tag before i (f i) (f (par i))) ∧
      s ≤ 4 * ((range L).biUnion fun i => A i (f i)).card := by
  classical
  by_cases hz : s = 0
  · subst s
    simp only [pow_zero, mul_one] at many
    obtain ⟨f,inj,ok⟩ := order tag par before hp (S := S) (by omega)
    exact ⟨f,inj,ok,Nat.zero_le _⟩
  let H (r) := (range L).biUnion fun i => A i r
  obtain ⟨c,U,sub,large,good⟩ := coloring (Nat.pos_of_ne_zero hz) S H height
  let B i r := (A i r).image c
  let D (i r : ℕ) := univ.filter fun b => Carries L par (fun k => B k r) i b
  let state (i r : ℕ) := (tag i r,D i r)
  have size : L*(2*L*Fintype.card (σ × Finset (Fin s))) < U.card := by
    rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin]
    omega
  obtain ⟨f,inj,ok⟩ := order state par before hp size
  refine ⟨f,inj,fun i hi => ⟨sub (ok _ hi).1,congrArg Prod.fst (ok _ hi).2.1,(ok _ hi).2.2⟩,?_⟩
  have pos : 0 < L := by
    obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
    have h := height x hx
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e,hz] at h
  let W := (range L).biUnion fun i => A i (f i)
  have incl : (H (f 0)).image c ⊆ W.image c := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
    have witness : Carries L par (fun k => B k (f 0)) i (c a) :=
      .here (mem_image.mpr ⟨a,ha,rfl⟩)
    have pass (j) (hj : j < L) :
        Carries L par (fun k => B k (f (par j))) j (c a) →
        Carries L par (fun k => B k (f j)) j (c a) := by
      intro hx
      have eq : D j (f j) = D j (f (par j)) := congrArg Prod.snd (ok j hj).2.1
      have mem : c a ∈ D j (f (par j)) := mem_filter.mpr ⟨mem_univ _,hx⟩
      rw [← eq] at mem
      exact (mem_filter.mp mem).2
    obtain ⟨j,hj,mem⟩ := covered f (c a) pass pos (root hp' i (mem_range.mp hi) witness)
    obtain ⟨x,hx,eq⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨x,mem_biUnion.mpr ⟨j,mem_range.mpr hj,hx⟩,eq⟩
  exact (good _ (ok 0 pos).1).trans
    (Nat.mul_le_mul_left _ ((card_le_card incl).trans card_image_le))

end BDR.Sharp.Ordering
