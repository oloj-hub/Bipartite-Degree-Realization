import BDR.Lower.Bags

/-!
# Successive tiles

The row coordinates x and column coordinates y in a tile are measured
from its entrance. Its defect is their sum minus the area. The same
formula for any selected rows and columns computes a cut inequality.
It is symmetric in the two axes.
-/
namespace BDR.Lower
open Multiset

def defect (x y : Bag) := x.sum + y.sum - num x * num y

def Inside (x : Bag) (m : ℤ) := ∀ z ∈ x, 0 ≤ z ∧ z ≤ m

structure Box (x y : Bag) : Prop where
  row : Inside x (num y)
  col : Inside y (num x)

/-- Slack a on entry, b on exit, and nonnegative slack at every cut. -/
structure Pass (x y : Bag) (a b : ℤ) : Prop where
  ends : b = a + defect x y
  cut : ∀ i ≤ x, ∀ j ≤ y, 0 ≤ a + defect i j

variable {x y z w i j : Bag} {a b c : ℤ}

@[simp] theorem defect_zero (x : Bag) : defect x 0 = x.sum := by simp [defect]
@[simp] theorem zero_defect (x : Bag) : defect 0 x = x.sum := by simp [defect]

theorem defect_swap (x y : Bag) : defect x y = defect y x := by
  unfold defect
  ring

theorem defect_join (x y z w : Bag) :
    defect (x + shift (num y) z) (y + shift (num x) w) = defect x y + defect z w := by
  simp [defect]
  ring

theorem Inside.sub (h : Inside x a) (e : i ≤ x) : Inside i a :=
  fun _ hz => h _ (subset_of_le e hz)

theorem Inside.lower (h : Inside x a) : 0 ≤ x.sum :=
  by simpa using le_mass (s := x) (z := 0) (fun z hz => (h z hz).1)

theorem Inside.upper (h : Inside x a) : x.sum ≤ num x*a :=
  mass_le (fun z hz => (h z hz).2)

theorem Inside.join (h : Inside x a) (k : Inside z b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Inside (x + shift a z) (a+b) := by
  intro v hv
  rcases mem_add.mp hv with hx|hz
  · have := h _ hx
    omega
  · obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    have := k _ hu
    omega

theorem Box.symm (h : Box x y) : Box y x := ⟨h.col,h.row⟩

theorem Box.join (h : Box x y) (k : Box z w) :
    Box (x + shift (num y) z) (y + shift (num x) w) := by
  constructor <;> rw [num_add,num_shift]
  · exact h.row.join k.row (num_nn _) (num_nn _)
  · exact h.col.join k.col (num_nn _) (num_nn _)

/-- Omitted rows and columns can increase the slack by at most the area
of their intersection. -/
theorem Box.exit (h : Box x y) (u : i ≤ x) (v : j ≤ y) :
    defect x y ≤ defect i j + (num x-num i)*(num y-num j) := by
  obtain ⟨r,rfl⟩ := Multiset.le_iff_exists_add.mp u
  obtain ⟨s,rfl⟩ := Multiset.le_iff_exists_add.mp v
  have e := (h.row.sub (le_add_left _ _)).upper
  have f := (h.col.sub (le_add_left _ _)).upper
  simp only [defect,num_add,sum_add] at e f ⊢
  linarith

namespace Pass

theorem symm (h : Pass x y a b) : Pass y x a b :=
  ⟨by rw [h.ends,defect_swap],fun i u j v => by rw [defect_swap]; exact h.cut j v i u⟩

theorem first (h : Pass x y a b) : 0 ≤ a := by
  simpa using h.cut 0 (zero_le _) 0 (zero_le _)

theorem last (h : Pass x y a b) : 0 ≤ b := by
  rw [h.ends]
  exact h.cut _ le_rfl _ le_rfl

theorem nil (ha : 0 ≤ a) : Pass 0 0 a a :=
  ⟨by simp,by intro i u j v; simp [le_antisymm u (Multiset.zero_le _),le_antisymm v (Multiset.zero_le _),ha]⟩

/-- The mixed terms of a cut pay for the missing part of one of the two
tiles. Which one depends only on the number of selected rows. -/
theorem join (h : Pass x y a b) (k : Pass z w b c) (u : Box x y) (v : Box z w) :
    Pass (x + shift (num y) z) (y + shift (num x) w) a c := by
  refine ⟨by rw [defect_join,k.ends,h.ends,add_assoc],?_⟩
  intro i hi j hj
  obtain ⟨r,r',hr,hr',rfl⟩ := parts hi
  obtain ⟨s,s',hs,hs',rfl⟩ := parts hj
  obtain ⟨p,hp,rfl⟩ := fromMap hr'
  obtain ⟨q,hq,rfl⟩ := fromMap hs'
  change 0 ≤ a + defect (r + shift (num y) p) (s + shift (num x) q)
  have e : defect (r + shift (num y) p) (s + shift (num x) q) =
      defect r s + defect p q + (num x-num r)*num q + (num y-num s)*num p := by
    simp [defect]; ring
  rw [e]
  have w₀ := sub_nonneg.mpr (num_le hs)
  rcases le_total (num p) (num x-num r) with l|l
  · have f : 0 ≤ defect p q + (num x-num r)*num q := by
      unfold defect
      linarith [(v.row.sub hp).lower,(v.col.sub hq).lower,mul_le_mul_of_nonneg_right l (num_nn q)]
    linarith only [h.cut _ hr _ hs,f,mul_nonneg w₀ (num_nn p)]
  · linarith only [k.cut _ hp _ hq,h.ends,u.exit hr hs,mul_le_mul_of_nonneg_left l w₀,
      mul_nonneg (sub_nonneg.mpr (num_le hr)) (num_nn q)]

theorem split (h : Pass (x + shift (num y) z) (y + shift (num x) w) a c) :
    Pass x y a (a+defect x y) ∧ Pass z w (a+defect x y) c := by
  refine ⟨⟨rfl,fun i hi j hj => h.cut _ (hi.trans (le_add_right _ _)) _
    (hj.trans (le_add_right _ _))⟩,⟨by rw [h.ends,defect_join,add_assoc],?_⟩⟩
  intro i hi j hj
  rw [add_assoc,← defect_join]
  exact h.cut _ (add_le_add le_rfl (map_le_map hi)) _ (add_le_add le_rfl (map_le_map hj))

theorem split_at (h : Pass (x + shift (num y) z) (y + shift (num x) w) a c)
    (e : b = a + defect x y) : Pass x y a b ∧ Pass z w b c := e.symm ▸ h.split

end Pass
end BDR.Lower
