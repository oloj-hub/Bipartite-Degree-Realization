import BDR.GridRepeat
import BDR.GridEntries

/-! # Entries supplied by the two alternatives of each triple

Use one list for each endpoint that can be paired with the common
opposite token. The two lists have separate colors. Their conflicts
are then handled by the general correction table.
-/

namespace BDR.Sharp
open Finset Function

variable {n H q m X Y : ℕ} {G : MarkedGrid n H q} {U : Type*}
  {row lo hi : U → ℕ} {v : U} {I : ColInterval}

private theorem triple_entries_aux
    (x y : Bool → Fin (2^m) → ℕ)
    (xi : ∀ b, Injective (x b)) (yi : ∀ b, Injective (y b))
    (mem : ∀ b j, x b j ∈ G.up (row v) ∧ y b j ∈ G.down (row v) ∧
      lo v ≤ G.pos (row v) (x b j) ∧ G.pos (row v) (x b j) ≤ hi v ∧
      lo v ≤ G.pos (row v) (y b j) ∧ G.pos (row v) (y b j) ≤ hi v)
    (ok : row v < H)
    (bound : ∀ b j, |(G.pos (row v) (y b j) : ℤ) - G.pos (row v) (x b j)| ≤ (2 : ℤ)^Y)
    (diff : ∀ j, let a := fun b => (G.pos (row v) (y b j) : ℤ) - G.pos (row v) (x b j)
      0 < |a true - a false| ∧ |a true - a false| ≤ (2 : ℤ)^X) :
    ∃ E : TerminalEntries G row lo hi (Bool × Fin (2^m)),
      (∀ j, E.group j = if j.1 then 2 else 3) ∧ (∀ j, E.vertex j = v) ∧
      (∀ j, |(E.value j : ℝ)| ≤ (2 : ℝ)^Y) ∧ PairEntries E.vertex E.value ((2 : ℝ)^X) (2^m) := by
  let p (j : Bool × Fin (2^m)) := GridSelection.single (x j.1 j.2) (y j.1 j.2)
  let a (j : Bool × Fin (2^m)) := (G.pos (row v) (y j.1 j.2) : ℤ) - G.pos (row v) (x j.1 j.2)
  have valid (j) : (p j).Funded (G.pos (row v)) (G.up (row v)) (G.down (row v))
      (lo v) (hi v) (a j) |(a j : ℝ)| := by
    obtain ⟨mx,my,xl,xh,yl,yh⟩ := mem j.1 j.2
    unfold p a
    rw [← GridSelection.single_gain]
    apply GridSelection.funded_of_mono
    · simp [GridSelection.Inside,GridSelection.single,mx,my,xl,xh,yl,yh]
    · rcases le_total (G.pos (row v) (x j.1 j.2)) (G.pos (row v) (y j.1 j.2)) with h|h
      · exact .inl (GridSelection.single_profile_mono h)
      · right
        intro s t hst
        simp only [GridSelection.profile,GridSelection.single,sum_singleton]
        omega
  have small (j) : (p j).support.card ≤ 2 := by
    exact (card_union_le _ _).trans (by simp [p,GridSelection.single])
  let group (j : Bool × Fin (2^m)) : Fin 4 := if j.1 then 2 else 3
  have sep (j k) (same : group j = group k) (ne : j ≠ k) :
      Disjoint (p j).support (p k).support := by
    rcases j with ⟨b,i⟩
    rcases k with ⟨c,l⟩
    have same' : b = c := by
      cases b <;> cases c
      · rfl
      · exact False.elim ((by decide : (3 : Fin 4) ≠ 2) same)
      · exact False.elim ((by decide : (2 : Fin 4) ≠ 3) same)
      · rfl
    subst c
    have il : i ≠ l := fun h => ne (h ▸ rfl)
    have cross (u w) : x b u ≠ y b w := by
      intro e
      exact disjoint_left.mp (G.disjoint _ ok) (mem b u).1 (e.symm ▸ (mem b w).2.1)
    simp [p,GridSelection.support,GridSelection.single,(xi b).ne il.symm,(yi b).ne il.symm,
      cross l i, (cross i l).symm]
  let E : TerminalEntries G row lo hi (Bool × Fin (2^m)) :=
    ⟨fun _ => v,a,p,valid,small,group,sep⟩
  refine ⟨E, fun _ => rfl, fun _ => rfl, fun j => ?_, ?_⟩
  · have hb : |E.value j| ≤ (2 : ℤ)^Y := bound _ _
    exact_mod_cast hb
  · let f (b : Bool) : Fin (2^m) ↪ Bool × Fin (2^m) :=
      ⟨fun j => (b,j),fun _ _ e => (Prod.mk.inj e).2⟩
    refine ⟨f true,f false,fun j => ⟨rfl,?_,?_⟩⟩
    · have hd : 0 < |E.value (f true j) - E.value (f false j)| := (diff j).1
      exact_mod_cast hd
    · have hd : |E.value (f true j) - E.value (f false j)| ≤ (2 : ℤ)^X := (diff j).2
      exact_mod_cast hd

theorem triple_entries
    (hl : lo v ≤ G.mark (row v) I.left) (hh : G.mark (row v) I.right ≤ hi v)
    (triples : (G.restrictStock (row v) I).LocalTriples m X Y) :
    ∃ E : TerminalEntries G row lo hi (Bool × Fin (2^m)),
      (∀ j, E.group j = if j.1 then 2 else 3) ∧ (∀ j, E.vertex j = v) ∧
      (∀ j, |(E.value j : ℝ)| ≤ (2 : ℝ)^Y) ∧ PairEntries E.vertex E.value ((2 : ℝ)^X) (2^m) := by
  obtain ⟨b,x,y,z,ix,iy,iz,_,lt,ok⟩ := triples
  let u (c : Bool) := if c then x else y
  have iu (c : Bool) : Injective (u c) := by cases c; exact iy; exact ix
  have hv : row v < H := (mem_filter.mp (ok ⟨0,Nat.pow_pos (by decide)⟩).1).2.1
  change ∀ j, G.pos (row v) (x j) < G.pos (row v) (y j) at lt
  cases b with
  | true =>
    simp only [MarkedGrid.restrictStock, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, mem_filter] at ok
    refine triple_entries_aux u (fun _ => z) iu (fun _ => iz) ?_ hv ?_ ?_
    · intro c j
      obtain ⟨⟨mx,_,xl,xh⟩,⟨my,_,yl,yh⟩,⟨mz,_,zl,zh⟩,_⟩ := ok j
      cases c
      · exact ⟨my,mz,hl.trans yl,yh.trans hh,hl.trans zl,zh.trans hh⟩
      · exact ⟨mx,mz,hl.trans xl,xh.trans hh,hl.trans zl,zh.trans hh⟩
    · intro c j
      have := ok j
      have := lt j
      rw [show (2 : ℤ)^Y = ((2^Y : ℕ) : ℤ) by norm_cast, abs_le]
      cases c <;> simp only [u, Bool.false_eq_true, ↓reduceIte] <;> omega
    · intro j
      have := ok j
      have := lt j
      simp only [u,Bool.false_eq_true,↓reduceIte]
      rw [show (2 : ℤ)^X = ((2^X : ℕ) : ℤ) by norm_cast, abs_of_pos (by omega)]
      omega
  | false =>
    simp only [MarkedGrid.restrictStock, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, mem_filter] at ok
    refine triple_entries_aux (fun _ => z) u (fun _ => iz) iu ?_ hv ?_ ?_
    · intro c j
      obtain ⟨⟨mx,_,xl,xh⟩,⟨my,_,yl,yh⟩,⟨mz,_,zl,zh⟩,_⟩ := ok j
      cases c
      · exact ⟨mz,my,hl.trans zl,zh.trans hh,hl.trans yl,yh.trans hh⟩
      · exact ⟨mz,mx,hl.trans zl,zh.trans hh,hl.trans xl,xh.trans hh⟩
    · intro c j
      have := ok j
      have := lt j
      rw [show (2 : ℤ)^Y = ((2^Y : ℕ) : ℤ) by norm_cast, abs_le]
      cases c <;> simp only [u, Bool.false_eq_true, ↓reduceIte] <;> omega
    · intro j
      have := ok j
      have := lt j
      simp only [u,Bool.false_eq_true,↓reduceIte]
      rw [show (2 : ℤ)^X = ((2^X : ℕ) : ℤ) by norm_cast, abs_of_neg (by omega)]
      omega

end BDR.Sharp
