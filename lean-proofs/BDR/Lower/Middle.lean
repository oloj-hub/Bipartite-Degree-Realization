import BDR.Lower.Panels

/-! # Tiles whose entries lie in the middle third -/
namespace BDR.Lower
open Multiset

def Mid (w x : ℤ) := w ≤ 3*x ∧ 3*x ≤ 2*w
def Middle (s : Bag) (w : ℤ) := ∀ x ∈ s, Mid w x

namespace Middle
variable {r s t : Bag} {w x y n : ℤ}

theorem inside (h : Middle s w) : Inside s w :=
  fun u hu => by have := h u hu; unfold Mid at this; omega

theorem sub (h : Middle s w) (e : r ≤ s) : Middle r w :=
  fun _ hu => h _ (subset_of_le e hu)

theorem add (h : Middle s w) (k : Middle t w) : Middle (s+t) w := by
  intro u hu
  exact (mem_add.mp hu).elim (h _) (k _)

theorem rep (h : Mid w x) : Middle (copies n x) w :=
  fun u hu => by rw [eq_of_mem_replicate hu]; exact h

theorem single (h : Mid w x) : Middle {x} w :=
  fun u hu => by rw [mem_singleton.mp hu]; exact h

theorem total (h : Middle s w) : num s*w ≤ 3*s.sum ∧ 3*s.sum ≤ 2*num s*w := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    have := h x (mem_cons_self _ _)
    have p := ih (fun _ hv => h _ (mem_cons_of_mem hv))
    rw [← singleton_add, num_add, num_one,sum_add,sum_singleton]
    unfold Mid at this
    constructor <;> linarith

/-- It suffices to test the two boundary slacks. In the first half of
the tile compare with the entrance, and in the second half with the exit. -/
theorem pass {a b : ℤ} (u : Middle s (num t)) (v : Middle t (num s))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : b = a + defect s t) : Pass s t a b := by
  refine ⟨e,?_⟩
  intro i hi j hj
  rcases le_total (2*num i) (num s) with h|h
  · unfold defect
    linarith only [ha,(u.sub hi).total.1,(v.sub hj).total.1,
      mul_le_mul_of_nonneg_right h (num_nn j),mul_le_mul_of_nonneg_left (num_le hj) (num_nn i)]
  obtain ⟨r,rfl⟩ := Multiset.le_iff_exists_add.mp hi
  obtain ⟨c,rfl⟩ := Multiset.le_iff_exists_add.mp hj
  have p := (u.sub (le_add_left _ _)).total.2
  have q := (v.sub (le_add_left _ _)).total.2
  have z := mul_le_mul_of_nonneg_right h (num_nn c)
  simp only [num_add,sum_add,defect] at p q e z ⊢
  linarith only [e,hb,p,q,z,mul_nonneg (num_nn r) (num_nn j)]

end Middle

/-- The two dimensions are the coordinate ranges, in order. -/
structure Tile (x y : Bag) (w h : ℤ) : Prop where
  rows : num x = h
  cols : num y = w
  left : Inside x w
  right : Inside y h

namespace Tile
variable {x y r s : Bag} {a b c w h u v : ℤ}

theorem box (t : Tile x y w h) : Box x y :=
  ⟨by rw [t.cols]; exact t.left, by rw [t.rows]; exact t.right⟩

theorem symm (t : Tile x y w h) : Tile y x h w := ⟨t.cols,t.rows,t.right,t.left⟩

theorem nn (t : Tile x y w h) : 0 ≤ w ∧ 0 ≤ h := by
  rw [← t.rows,← t.cols]
  exact ⟨num_nn _,num_nn _⟩

theorem join (t : Tile x y w h) (l : Tile r s u v) :
    Tile (x + shift w r) (y + shift h s) (w+u) (h+v) :=
  ⟨by simp [t.rows,l.rows],by simp [t.cols,l.cols],
   t.left.join l.left t.nn.1 l.nn.1,t.right.join l.right t.nn.2 l.nn.2⟩

theorem defect_add (t : Tile x y w h) (r s : Bag) :
    defect (x + shift w r) (y + shift h s) = defect x y + defect r s := by
  rw [← t.rows,← t.cols,defect_join]

theorem glue (t : Tile x y w h) (l : Tile r s u v) (p : Pass x y a b) (q : Pass r s b c) :
    Pass (x + shift w r) (y + shift h s) a c := by
  rw [← t.rows,← t.cols]
  exact p.join q t.box l.box

theorem separate (t : Tile x y w h) (p : Pass (x + shift w r) (y + shift h s) a c)
    (e : b = a + defect x y) : Pass x y a b ∧ Pass r s b c := by
  rw [← t.rows,← t.cols] at p
  exact p.split_at e

theorem nil : Tile 0 0 0 0 := ⟨by simp,by simp,by simp [Inside],by simp [Inside]⟩

theorem vert (z : 0 ≤ h) : Tile (copies h 0) 0 0 h :=
  ⟨num_copies z _,num_zero,fun _ hx => by rw [eq_of_mem_replicate hx]; simp,by simp [Inside]⟩

theorem horiz (z : 0 ≤ w) : Tile 0 (copies w 0) w 0 := (vert z).symm

end Tile

theorem Pass.vert {a h : ℤ} (z : 0 ≤ a) : Pass (copies h 0) 0 a a := by
  refine ⟨by simp [copies],?_⟩
  intro i hi j hj
  have u : Inside i 0 := fun _ hx => by rw [eq_of_mem_replicate (subset_of_le hi hx)]; simp
  rw [le_antisymm hj (zero_le _),defect_zero]
  exact add_nonneg z u.lower

theorem Pass.horiz {a w : ℤ} (z : 0 ≤ a) : Pass 0 (copies w 0) a a := (Pass.vert z).symm

end BDR.Lower
