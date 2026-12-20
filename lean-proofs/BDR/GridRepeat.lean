import BDR.GridPrimary
import Mathlib.Combinatorics.Pigeonhole

/-! # Repeating correction types in one panel

Each offered type occurs in at least B⁵ disjoint intervals.
For triples, keep intervals with a common choice of the repeated
token type. This still leaves at least B⁴ intervals. After joining
the copies only the two tokens in the same triple need be ordered.
-/

namespace BDR.Sharp
open Finset Function

/-- Across triples the two families are disjoint. Within each triple
the first endpoint is strictly to the left of the second. -/
def GridGrowth.Stock.LocalTriples (s : GridGrowth.Stock) (count X U : ℕ) : Prop :=
  ∃ (side : Bool) (x y z : Fin (2^count) → ℕ),
    Injective x ∧ Injective y ∧ Injective z ∧
    (∀ k l, x k ≠ y l) ∧ (∀ k, s.pos (x k) < s.pos (y k)) ∧
    ∀ k, x k ∈ s.tokens side ∧ y k ∈ s.tokens side ∧ z k ∈ s.tokens (!side) ∧
      s.pos (y k) ≤ s.pos (x k) + 2^X ∧
      (if side then s.pos (y k) < s.pos (z k) ∧ s.pos (z k) ≤ s.pos (x k) + 2^U
       else s.pos (z k) < s.pos (x k) ∧ s.pos (y k) ≤ s.pos (z k) + 2^U)

namespace Representative
variable {n H q T a i m X Y U Z : ℕ} {G : MarkedGrid n H q} (R : Representative G T a)

def panel : ColInterval :=
  ⟨(initialInterval T a R.b 0).left, (initialInterval T a R.b (2^(8*T)-1)).right⟩

private abbrev copyStock (i k : ℕ) := G.restrictStock (i+1) (initialInterval T a R.b k)

private theorem in_stock {k v : ℕ} {side : Bool} (ht : 1 ≤ T) (hq : 2^(3000*T) ≤ q)
    (hk : k < 2^(8*T)) (hv : v ∈ (R.copyStock i k).tokens side) :
    v ∈ (G.restrictStock (i+1) R.panel).tokens side := by
  obtain ⟨mem,row,l,r⟩ := mem_filter.mp hv
  obtain ⟨low,high⟩ := R.in_panel ht hq row hk
  exact mem_filter.mpr ⟨mem,row,low.trans l,r.trans high⟩

private theorem same_copy {j k v : ℕ} {side side' : Bool} (ht : 1 ≤ T) (hq : 2^(3000*T) ≤ q)
    (hj : j < 2^(8*T)) (hk : k < 2^(8*T))
    (hv : v ∈ (R.copyStock i j).tokens side) (hw : v ∈ (R.copyStock i k).tokens side') :
    j = k := by
  obtain ⟨_,row,l,r⟩ := mem_filter.mp hv
  obtain ⟨_,_,l',r'⟩ := mem_filter.mp hw
  rcases lt_trichotomy j k with h|h|h
  · have sep := initialInterval_sep (a := a) (a' := a) R.hb hj
      (Or.inr ⟨rfl,Or.inr ⟨rfl,h⟩⟩)
    have bd := (initialInterval_bounds ht R.ha R.hb hk).2
    have lr : (initialInterval T a R.b k).left ≤ (initialInterval T a R.b k).right :=
      Nat.le_add_right _ _
    exact False.elim ((l'.trans r).not_gt (G.strict _ _ _ row (by omega) (by omega)))
  · exact h
  · have sep := initialInterval_sep (a := a) (a' := a) R.hb hk
      (Or.inr ⟨rfl,Or.inr ⟨rfl,h⟩⟩)
    have bd := (initialInterval_bounds ht R.ha R.hb hj).2
    have lr : (initialInterval T a R.b j).left ≤ (initialInterval T a R.b j).right :=
      Nat.le_add_right _ _
    exact False.elim ((l.trans r').not_gt (G.strict _ _ _ row (by omega) (by omega)))

private theorem copy_inj {S : Finset ℕ} (ht : 1 ≤ T) (hq : 2^(3000*T) ≤ q)
    (hk : ∀ j : S, j.val < 2^(8*T))
    (x : S → Fin (2^m) → ℕ) (side : S → Bool)
    (inj : ∀ j, Injective (x j)) (mem : ∀ j l, x j l ∈ (R.copyStock i j.val).tokens (side j)) :
    Injective (fun z : S × Fin (2^m) => x z.1 z.2) := by
  rintro ⟨j,l⟩ ⟨k,u⟩ (e : x j l = x k u)
  have hj : j = k := Subtype.ext (R.same_copy ht hq (hk j) (hk k) (mem j l) (e.symm ▸ mem k u))
  subst k
  rw [inj j e]

private theorem slots {S : Finset ℕ} (size : 2^(5*T) ≤ S.card) (ht : 1 ≤ T)
    (need : Z ≤ m + 2*T) (color : S → Bool) :
    ∃ b : Bool, ∃ e : Fin (2^(2*T+Z)) ↪ S × Fin (2^m), ∀ l, color (e l).1 = b := by
  have many : Fintype.card Bool * 2^(4*T) ≤ Fintype.card S := by
    rw [Fintype.card_bool,Fintype.card_coe, ← Nat.pow_succ']
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans size
  obtain ⟨b,hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card color many
  let F := univ.filter (fun j => color j = b)
  have ample : Fintype.card (Fin (2^(2*T+Z))) ≤ Fintype.card (F × Fin (2^m)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    apply le_trans _ (Nat.mul_le_mul_right _ hb)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le ample
  exact ⟨b, f.trans ((Embedding.subtype _).prodMap (Embedding.refl _)),
    fun l => (mem_filter.mp (f l).1.property).2⟩

/-- The repeated signs occupy only the correction panel. -/
theorem repeat_signs (ht : 1 ≤ T) (hq : 2^(3000*T) ≤ q) (hi : i < T^5)
    (hm : m ≤ T^3+1) (hy : Y ≤ T^3+1) (need : Z ≤ m + 2*T)
    (one : (G.restrictStock (i+1) (R.panelInterval R.b)).Signs m Y) :
    (G.restrictStock (i+1) R.panel).Signs (2*T+Z) Y := by
  let τ : Catalogue T := (1,⟨i,hi⟩,⟨m,by omega⟩,⟨Y,by omega⟩,⟨0,by omega⟩)
  obtain ⟨S,size,mem⟩ := R.frequent τ one
  intro side
  have all (j : S) : (R.copyStock i j.val).Signs m Y := (mem _ j.property).2
  choose x y hx hy ok using (fun j => all j side)
  obtain ⟨_,e,_⟩ := slots size ht need (fun _ => side)
  have idx (j : S) := (mem _ j.property).1
  have xi := R.copy_inj ht hq idx x (fun _ => side) hx (fun j l => (ok j l).1)
  have yi := R.copy_inj ht hq idx y (fun _ => !side) hy (fun j l => (ok j l).2.1)
  refine ⟨_,_,xi.comp e.injective,yi.comp e.injective,fun l => ?_⟩
  obtain ⟨mx,my,lt,up⟩ := ok (e l).1 (e l).2
  exact ⟨R.in_stock ht hq (idx _) mx, R.in_stock ht hq (idx _) my, lt, up⟩

/-- Two alternatives of a triple share their opposite token. Swaps
in different triples have disjoint endpoints, even after repetition. -/
theorem repeat_triples (ht : 1 ≤ T) (hq : 2^(3000*T) ≤ q) (hi : i < T^5)
    (hm : m ≤ T^3+1) (hx : X ≤ T^3+1) (hu : U ≤ T^3+1) (need : Y ≤ m + 2*T)
    (one : (G.restrictStock (i+1) (R.panelInterval R.b)).Triples m X U) :
    (G.restrictStock (i+1) R.panel).LocalTriples (2*T+Y) X U := by
  let τ : Catalogue T := (2,⟨i,hi⟩,⟨m,by omega⟩,⟨X,by omega⟩,⟨U,by omega⟩)
  obtain ⟨S,size,mem⟩ := R.frequent τ one
  have all (j : S) : (R.copyStock i j.val).Triples m X U := (mem _ j.property).2
  unfold GridGrowth.Stock.Triples at all
  choose side x y z xinj yinj zinj sep ok using all
  obtain ⟨b,e,eq⟩ := slots size ht need side
  have idx (j : S) := (mem _ j.property).1
  have xi := R.copy_inj ht hq idx x side xinj (fun j l => (ok j l).1)
  have yi := R.copy_inj ht hq idx y side yinj (fun j l => (ok j l).2.1)
  have zi := R.copy_inj ht hq idx z (fun j => !side j) zinj (fun j l => (ok j l).2.2.1)
  refine ⟨b,_,_,_,xi.comp e.injective,yi.comp e.injective,zi.comp e.injective,?_,
    fun l => sep (e l).1 (e l).2 (e l).2,fun l => ?_⟩
  · intro l t h
    change x (e l).1 (e l).2 = y (e t).1 (e t).2 at h
    have same : (e l).1 = (e t).1 := Subtype.ext (R.same_copy ht hq (idx _) (idx _)
      (ok (e l).1 (e l).2).1 (h.symm ▸ (ok (e t).1 (e t).2).2.1))
    rw [same] at h
    exact (sep (e t).1 (e l).2 (e t).2).ne (congrArg _ h)
  · rw [← eq l]
    obtain ⟨mx,my,mz,span,bounds⟩ := ok (e l).1 (e l).2
    exact ⟨R.in_stock ht hq (idx _) mx, R.in_stock ht hq (idx _) my,
      R.in_stock ht hq (idx _) mz, span, bounds⟩

end Representative
end BDR.Sharp
