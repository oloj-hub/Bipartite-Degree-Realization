import BDR.GridPhaseData
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
open Finset

/-!
# Small groups of rational phases

One may adjoin a generator to a finite group by taking consecutive
translates up to its first return. This description both counts the
new elements and supplies a short positive word for each one.
-/

namespace BDR.Sharp.PhaseGroup
noncomputable section

variable {G : Type*} [AddCommGroup G] {H S : Finset G}

structure Closed (H : Finset G) : Prop where
  zero : 0 ∈ H
  add : ∀ ⦃x y⦄, x ∈ H → y ∈ H → x+y ∈ H

def Words (S H : Finset G) : Prop :=
  ∀ x ∈ H, ∃ w : List G, (∀ a ∈ w, a ∈ S) ∧ w.sum = x ∧ w.length < H.card

namespace Closed

lemma sub (h : Closed H) {x y} (hx : x ∈ H) (hy : y ∈ H) : x-y ∈ H := by
  obtain ⟨z, hz, e⟩ := surjOn_of_injOn_of_card_le (s := H) (t := H) (· + y) (fun z hz => h.add hz hy)
    (fun a _ b _ => add_right_cancel) le_rfl hx
  rwa [← e, add_sub_cancel_right]

lemma nsmul (h : Closed H) {x} (hx : x ∈ H) (n : ℕ) : n • x ∈ H := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => rw [succ_nsmul]; exact h.add ih hx

lemma zsmul (h : Closed H) {x} (hx : x ∈ H) (n : ℤ) : n • x ∈ H := by
  rcases Int.natAbs_eq n with e | e
  · rw [e, natCast_zsmul]
    exact h.nsmul hx _
  · rw [e, neg_smul, natCast_zsmul]
    simpa using h.sub h.zero (h.nsmul hx n.natAbs)

lemma sum {ι : Type*} {f : ι → G} {s : Finset ι}
    (h : Closed H) (hf : ∀ i ∈ s, f i ∈ H) : (∑ i ∈ s, f i) ∈ H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact h.add (hf i (mem_insert_self _ _)) (ih (fun j hj => hf j (mem_insert_of_mem hj)))

lemma adjoin (h : Closed H) (hw : Words S H)
    {x : G} (hx : x ∈ S) {d : ℕ} (hd : 0 < d) (ht : d • x = 0) :
    ∃ K, Closed K ∧ Words S K ∧ H ⊆ K ∧ x ∈ K ∧ K.card ≤ H.card*d := by
  classical
  have run : ∃ n : ℕ, 0 < n ∧ n • x ∈ H := ⟨d, hd, ht ▸ h.zero⟩
  let k := Nat.find run
  obtain ⟨hk, ret⟩ : 0 < k ∧ k • x ∈ H := Nat.find_spec run
  have kd : k ≤ d := Nat.find_min' run ⟨hd, by rw [ht]; exact h.zero⟩
  let f (p : G × ℕ) := p.1 + p.2 • x
  let K := (H ×ˢ range k).image f
  have insert (a) (ha : a ∈ H) (n : ℕ) : a + n • x ∈ K := by
    have h₁ : (k*(n/k)) • x ∈ H := by
      rw [Nat.mul_comm, mul_smul]
      exact h.nsmul ret _
    refine mem_image.mpr ⟨(a + (k*(n/k)) • x, n%k),
      mem_product.mpr ⟨h.add ha h₁, mem_range.mpr (Nat.mod_lt _ hk)⟩, ?_⟩
    simp only [f, add_assoc, ← add_nsmul, Nat.div_add_mod]
  have distinct (a b : G) (ha : a ∈ H) (hb : b ∈ H) (m n : ℕ) (hm : m < k)
      (e : a + m • x = b + n • x) : m ≤ n := by
    by_contra! hn
    apply Nat.find_min run (show m-n < k by omega)
    refine ⟨by omega, ?_⟩
    have eq : (m-n) • x = b-a := by
      rw [sub_nsmul x hn.le, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add, add_comm _ a]
      exact e
    rw [eq]
    exact h.sub hb ha
  have inj : Set.InjOn f ↑(H ×ˢ range k) := by
    rintro ⟨a,m⟩ ha ⟨b,n⟩ hb eq
    obtain ⟨ha,hm⟩ := mem_product.mp ha
    obtain ⟨hb,hn⟩ := mem_product.mp hb
    have e := le_antisymm (distinct _ _ ha hb m n (mem_range.mp hm) eq)
      (distinct _ _ hb ha n m (mem_range.mp hn) eq.symm)
    subst n
    exact Prod.ext (add_right_cancel (show a+m • x = b+m • x from eq)) rfl
  have card : K.card = H.card*k := by rw [show K = _ from rfl, card_image_of_injOn inj,
      card_product, card_range]
  have subH : H ⊆ K := fun a ha => by simpa using insert a ha 0
  refine ⟨K, ⟨subH h.zero, ?_⟩, ?_, subH, by simpa using insert 0 h.zero 1,
    card.le.trans (Nat.mul_le_mul_left _ kd)⟩
  · intro p q hp hq
    obtain ⟨⟨a,m⟩, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨⟨b,n⟩, hb, rfl⟩ := mem_image.mp hq
    simp only [f]
    rw [add_add_add_comm, ← add_nsmul]
    exact insert _ (h.add (mem_product.mp ha).1 (mem_product.mp hb).1) _
  · intro p hp
    obtain ⟨⟨a,m⟩, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨ha, hm⟩ := mem_product.mp ha
    obtain ⟨w,mem,total,len⟩ := hw _ ha
    refine ⟨w ++ List.replicate m x, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact mem y h
      · exact (List.mem_replicate.mp h).2.symm ▸ hx
    · simp only [List.sum_append, List.sum_replicate, total, f]
    · rw [List.length_append, List.length_replicate, card]
      have h₁ := mem_range.mp hm
      have h₂ := Nat.le_mul_of_pos_right H.card hk
      have h₄ := Nat.mul_le_mul_right (k-1) (show 1 ≤ H.card by omega)
      rw [Nat.mul_sub_left_distrib H.card, Nat.mul_one, Nat.one_mul] at h₄
      omega

end Closed

theorem generate {a b : ℕ} (ha : 0 < a)
    (period : ∀ x ∈ S, ∃ d : ℕ, 0 < d ∧ d ≤ b ∧ d • x = 0)
    (limit : ∀ H : Finset G, Closed H → Words S H → H.card ≤ a*b → H.card ≤ a) :
    ∃ H, Closed H ∧ Words S H ∧ S ⊆ H ∧ H.card ≤ a := by
  classical
  suffices ∀ A ⊆ S, ∃ H, Closed H ∧ Words S H ∧ A ⊆ H ∧ H.card ≤ a from this _ Subset.rfl
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨{0}, ⟨by simp, by simp⟩, ?_, empty_subset _, by rw [card_singleton]; exact ha⟩
    intro x hx
    refine ⟨[], by simp, by simpa using (mem_singleton.mp hx).symm, by simp⟩
  | insert x A _ ih =>
    intro sub
    obtain ⟨H, closed, words, subset, bound⟩ := ih ((subset_insert _ _).trans sub)
    have hx := sub (mem_insert_self _ _)
    obtain ⟨d, pos, dsmall, step⟩ := period x hx
    obtain ⟨K, hK, write, hHK, mem, size⟩ := closed.adjoin words hx pos step
    exact ⟨K, hK, write, insert_subset mem (subset.trans hHK),
      limit K hK write (size.trans (Nat.mul_le_mul bound dsmall))⟩

abbrev Circle := AddCircle (1 : ℝ)
abbrev Pair (g : ℕ) := ZMod g × Circle
variable {g : ℕ} {H : Finset (Pair g)}

def kernel (H : Finset (Pair g)) := H.filter fun x => x.1 = 0

lemma kernel_closed (h : Closed H) : Closed (kernel H) := by
  refine ⟨mem_filter.mpr ⟨h.zero, rfl⟩, ?_⟩
  intro x y hx hy
  obtain ⟨hx, ex⟩ := mem_filter.mp hx
  obtain ⟨hy, ey⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨h.add hx hy, by simp [ex, ey]⟩

lemma card_bound [NeZero g] (h : Closed H) : H.card ≤ g*(kernel H).card := by
  classical
  have ex (a : ZMod g) : ∃ y : Pair g, (∃ x ∈ H, x.1 = a) → y ∈ H ∧ y.1 = a := by
    by_cases hx : ∃ x ∈ H, x.1 = a
    · obtain ⟨x,hx⟩ := hx
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun e => (hx e).elim⟩
  choose lift hl using ex
  have e : g*(kernel H).card = ((univ : Finset (ZMod g)) ×ˢ kernel H).card := by
    rw [card_product, card_univ, ZMod.card]
  rw [e]
  apply card_le_card_of_injOn (fun x => (x.1, x - lift x.1))
  · intro x hx
    obtain ⟨hy, ey⟩ := hl x.1 ⟨x,hx,rfl⟩
    exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨h.sub hx hy, by simp [ey]⟩⟩
  · intro x hx y hy eq
    obtain ⟨e, e'⟩ := Prod.mk.inj eq
    rw [e] at e'
    exact sub_left_inj.mp e'

lemma kernel_pos (h : Closed H) : 0 < (kernel H).card :=
  card_pos.mpr ⟨0, (kernel_closed h).zero⟩

lemma annihilate (h : Closed H) {x} (hx : x ∈ kernel H) :
    (kernel H).card • x.2 = 0 := by
  have hh := kernel_closed h
  have e : (∑ y ∈ kernel H, (y.2 + x.2)) = ∑ y ∈ kernel H, y.2 := by
    exact sum_nbij' (· + x) (· - x) (fun _ hy => hh.add hy hx) (fun _ hy => hh.sub hy hx)
      (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _) (fun _ _ => rfl)
  rwa [sum_add_distrib, sum_const, add_eq_left] at e

lemma target (h : Closed H) (t : ℤ) :
    (0, (((t : ℝ) / (kernel H).card : ℝ) : Circle)) ∈ H := by
  classical
  let k := (kernel H).card
  have hk : 0 < k := kernel_pos h
  let f (a : ℕ) : Pair g := (0, (((a : ℝ)/k : ℝ) : Circle))
  have sub : kernel H ⊆ (range k).image f := by
    intro x hx
    obtain ⟨a, ha, ea⟩ := (AddCircle.nsmul_eq_zero_iff hk).mp (annihilate h hx)
    rw [mul_one] at ea
    exact mem_image.mpr ⟨a, mem_range.mpr ha, Prod.ext (mem_filter.mp hx).2.symm ea⟩
  have equal := eq_of_subset_of_card_le sub (card_image_le.trans (card_range k).le)
  have zero : k • (((t : ℝ)/k : ℝ) : Circle) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hk : (0 : ℝ) < k).ne']
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨t, by simp⟩
  obtain ⟨a, ha, ea⟩ := (AddCircle.nsmul_eq_zero_iff hk).mp zero
  rw [mul_one] at ea
  have mem : (0, (((t : ℝ)/k : ℝ) : Circle)) ∈ kernel H := by
    rw [equal]
    exact mem_image.mpr ⟨a, mem_range.mpr ha, Prod.ext rfl ea⟩
  exact (mem_filter.mp mem).1

lemma whole_iff {x : ℝ} : Whole x ↔ (x : Circle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  simp [Whole, eq_comm]

lemma integral {x : ℝ} (h : Closed H) (hx : ((0 : ZMod g), (x : Circle)) ∈ H) :
    Whole ((kernel H).card * x) := by
  rw [whole_iff, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  exact annihilate h (x := (0, (x : Circle))) (mem_filter.mpr ⟨hx,rfl⟩)

/-- Lift the residue projection back to the integers. One generator
of this additive subgroup determines the required common phase. -/
lemma linear (h : Closed H) (hg : 0 < g) :
    ∃ t : ℤ, ∀ (z : ℤ) (y : ℝ), ((z : ZMod g), (y : Circle)) ∈ H →
      Whole ((kernel H).card * y - t * (z : ℝ) / g) := by
  let D : AddSubgroup ℤ := {
    carrier := {z | ∃ y : ℝ, ((z : ZMod g), (y : Circle)) ∈ H}
    zero_mem' := ⟨0, by rw [Int.cast_zero, AddCircle.coe_zero]; exact h.zero⟩
    add_mem' := by
      rintro a b ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨x+y, by rw [Int.cast_add, AddCircle.coe_add]; exact h.add hx hy⟩
    neg_mem' := by
      rintro a ⟨x,hx⟩
      refine ⟨-x, ?_⟩
      rw [Int.cast_neg, AddCircle.coe_neg]
      simpa using h.sub h.zero hx }
  obtain ⟨a, ha⟩ := IsAddCyclic.exists_zsmul_surjective (G := D)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, ((a.val : ZMod g), (x : Circle)) ∈ H := a.property
  have gen (z : ℤ) (hz : z ∈ D) : ∃ k : ℤ, k * a.val = z := by
    obtain ⟨k, hk⟩ := ha ⟨z,hz⟩
    exact ⟨k, by simpa only [AddSubgroup.coe_zsmul, zsmul_eq_mul, Int.cast_id] using congrArg Subtype.val hk⟩
  have scale (k : ℤ) : (((k*a.val : ℤ) : ZMod g), (((k : ℝ)*x : ℝ) : Circle)) ∈ H := by
    rw [Int.cast_mul, show (k : ℝ)*x = k • x by rw [zsmul_eq_mul], AddCircle.coe_zsmul, ← zsmul_eq_mul]
    exact h.zsmul hx k
  have gin : (g : ℤ) ∈ D := by
    refine ⟨0, ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_self, AddCircle.coe_zero]
    exact h.zero
  obtain ⟨k, hk⟩ := gen g gin
  have kh := scale k
  rw [hk, Int.cast_natCast, ZMod.natCast_self] at kh
  obtain ⟨t, ht⟩ := integral h kh
  refine ⟨t, ?_⟩
  intro z y hy
  obtain ⟨m, hm⟩ := gen z ⟨y,hy⟩
  have sm := scale m
  rw [hm] at sm
  have diff : ((0 : ZMod g), ((y - m*x : ℝ) : Circle)) ∈ H := by
    rw [AddCircle.coe_sub]
    simpa only [Prod.mk_sub_mk, sub_self] using h.sub hy sm
  have hkr : (k : ℝ) * a.val = g := by exact_mod_cast hk
  have hmr : (m : ℝ) * a.val = z := by exact_mod_cast hm
  convert integral h diff using 1
  rw [← ht, ← hmr]
  field_simp
  rw [← hkr]
  ring

/-- A shortest subcollection with the prescribed sum has at least
one new subset sum at every step. -/
lemma small_remainder {ι : Type*} {A : Finset G} (h : Closed A)
    (J : Finset ι) (f : ι → G) (mem : ∀ i ∈ J, f i ∈ A) :
    ∃ K ⊆ J, J.card ≤ K.card + A.card ∧ (∑ i ∈ K, f i) = 0 := by
  classical
  let sums (s : Finset ι) := s.powerset.image (fun t => ∑ i ∈ t, f i)
  have enough (s : Finset ι) (minimal : ∀ t ⊆ s, (∑ i ∈ t, f i) = ∑ i ∈ s, f i → s ⊆ t) :
      s.card ≤ (sums s).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have small : ∀ t ⊆ s, (∑ j ∈ t, f j) = ∑ j ∈ s, f j → s ⊆ t := by
        intro t sub eq
        have hh := minimal (insert i t) (insert_subset_insert i sub)
          (by rw [sum_insert hi, sum_insert (show i ∉ t from fun e => hi (sub e)), eq])
        intro j hj
        exact (mem_insert.mp (hh (mem_insert_of_mem hj))).resolve_left (fun e => hi (e ▸ hj))
      have sub : sums s ⊆ sums (insert i s) :=
        image_subset_image (powerset_mono.mpr (subset_insert i s))
      have ne : ¬ sums (insert i s) ⊆ sums s := by
        intro he
        have ht := he (mem_image_of_mem (fun t => ∑ j ∈ t, f j)
          (mem_powerset.mpr (show insert i s ⊆ insert i s from Subset.rfl)))
        obtain ⟨t, ht, et⟩ := mem_image.mp ht
        have ts := mem_powerset.mp ht
        exact hi (ts (minimal t (ts.trans (subset_insert _ _)) et (mem_insert_self _ _)))
      rw [card_insert_of_notMem hi]
      exact (ih small).trans_lt (card_lt_card ⟨sub,ne⟩)
  let C := J.powerset.filter (fun s => (∑ i ∈ s, f i) = ∑ i ∈ J, f i)
  obtain ⟨s,hs,least⟩ := C.exists_min_image card ⟨J, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, rfl⟩⟩
  obtain ⟨hs,eq⟩ := mem_filter.mp hs
  have sj := mem_powerset.mp hs
  have many := enough s (fun t sub et => by
    have ht := least t (mem_filter.mpr ⟨mem_powerset.mpr (sub.trans sj), et.trans eq⟩)
    exact (eq_of_subset_of_card_le sub ht).symm.subset)
  have bound : sums s ⊆ A := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact h.sum (fun i hi => mem i (sj (mem_powerset.mp ht hi)))
  refine ⟨J \ s, sdiff_subset, ?_, ?_⟩
  · have := many.trans (card_le_card bound)
    rw [card_sdiff_of_subset sj]
    omega
  · rw [sum_sdiff_eq_sub sj, eq, sub_self]

end
end BDR.Sharp.PhaseGroup
