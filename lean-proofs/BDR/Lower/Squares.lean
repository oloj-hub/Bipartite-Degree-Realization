import BDR.Lower.AnchorCount
import BDR.Lower.Rectangles

/-! # Recovering the two squares before matching the two sorts of anchors -/
namespace BDR.Lower

open Multiset

def TwoLines (Q T k : ℤ) (a b c d : Tip) (r l : Batch) : Prop :=
  ∃ x y x' y' : Batch, r.Split x x' ∧ l.Split y y' ∧
    Gale (a.line Q T k 1 x) (c.line Q T k (-1) y) ∧
    Gale (b.line Q T k 1 x') (d.line Q T k (-1) y')

variable {Q T k e : ℤ} {a b c d : Tip} {r l : Batch}

private theorem orient {u v w z : Piece}
    (a b c d : Tip) (hu : Piece.Along T r u v) (hw : Piece.Along T l w z)
    (hu' : u.Linked T) (hv' : v.Linked T) (hw' : w.Linked T) (hz' : z.Linked T)
    (one : u.heads = 1) (two : w.heads = 1) (left : u.u = 1)
    (nu : num (u.data Q T k 1 a b) = Q) (nv : num (v.data Q T k 1 a b) = Q)
    (nw : num (w.data Q T k (-1) c d) = Q) (nz : num (z.data Q T k (-1) c d) = Q)
    (h : Gale (u.data Q T k 1 a b) (w.data Q T k (-1) c d))
    (h' : Gale (v.data Q T k 1 a b) (z.data Q T k (-1) c d)) :
    TwoLines Q T k a b c d r l ∨ TwoLines Q T k a b d c r l := by
  have := hu.ua
  have := hu.va
  have := hw.ua
  have := hw.va
  have := hw.fst.up
  have := hw.fst.us
  unfold Piece.heads at *
  rw [Piece.left_line hu' left (by omega) _ nu] at h
  rw [Piece.right_line hv' (by omega) (by omega) _ nv] at h'
  by_cases q : w.u = 1
  · rw [Piece.left_line hw' q (by omega) _ nw] at h
    rw [Piece.right_line hz' (by omega) (by omega) _ nz] at h'
    exact .inl ⟨_,_,_,_,hu.orig,hw.orig,h,h'⟩
  · rw [Piece.right_line hw' (by omega) (by omega) _ nw] at h
    rw [Piece.left_line hz' (by omega) (by omega) _ nz] at h'
    exact .inr ⟨_,_,_,_,hu.orig,hw.orig,h,h'⟩

/-- The frame labels are M, M², M³ and M⁴. After reading them, a cut
at the row helpers fixes the shape of each rectangle. -/
theorem squares {M : ℤ} (hM : 100*T^2 = M) (hQ : Q = M^5+1) (ht : 4 ≤ T)
    (ha : a.Good Q T) (hb : b.Good Q T) (hc : c.Good Q T) (hd : d.Good Q T)
    (xa : a.label = M) (xb : b.label = M^2) (yc : c.label = M^3) (yd : d.label = M^4)
    (nr : num r.all + 2 ≤ T) (nl : num l.all + 2 ≤ T)
    (ur : ∀ x ∈ r.code T k 1, 1 ≤ x ∧ x ≤ 4*T)
    (ul : ∀ x ∈ l.code T k (-1), 1 ≤ x ∧ x ≤ 4*T)
    (H : Rectangles Q (axis Q T k 1 a b r) (axis Q T k (-1) c d l)) :
    TwoLines Q T k a b c d r l ∨ TwoLines Q T k a b d c r l := by
  obtain ⟨A,B,C,D,e,h₁,h₂,nA,nB,nC,nD,h,g⟩ := H
  obtain ⟨u,v,hu,rfl,rfl⟩ := Piece.split ha (by omega) h₁
  obtain ⟨w,z,hw,rfl,rfl⟩ := Piece.split hc (by omega) h₂
  have nr' := num_le hu.orig.sub
  have nl' := num_le hw.orig.sub
  have nl'' := num_le hw.orig.flip.sub
  have sr := Piece.small_rest (k := k) (s := 1) hu.fst ha hb (by omega)
    (fun x hx => ur x (subset_of_le ((le_add_right _ _).trans_eq (hu.orig.join _ _ _)) hx))
  have sl := Piece.small_rest (k := k) (s := -1) hw.fst hc hd (by omega)
    (fun x hx => ul x (subset_of_le ((le_add_right _ _).trans_eq (hw.orig.join _ _ _)) hx))
  have hq : 100*T^2 ≤ Q := by
    rw [hM, hQ]
    have hpos : 0 < M := by rw [← hM]; positivity
    have hh : M^1 ≤ M^5 := pow_le_pow_right₀ (by omega) (by decide)
    rw [pow_one] at hh
    omega
  have dig : u.i = u.u*T ∧ u.j = u.v*T ∧ w.i = w.u*T ∧ w.j = w.v*T ∧
      e = w.heads - u.heads := by
    rw [hQ] at nA nC h
    exact Piece.digits hM ha.Tpos xa xb yc yd hu.fst hw.fst sr sl nA nC h
  obtain ⟨eu,eu',ew,ew',ee⟩ := dig
  have U : u.Linked T := ⟨hu.fst,eu,eu'⟩
  have W : w.Linked T := ⟨hw.fst,ew,ew'⟩
  have V : v.Linked T := ⟨hu.snd, by
    rw [show v.u = 1-u.u by linarith [hu.ua]]
    linarith only [hu.ia,eu], by
    rw [show v.v = 1-u.v by linarith [hu.va]]
    linarith only [hu.ja,eu']⟩
  have Z : z.Linked T := ⟨hw.snd, by
    rw [show z.u = 1-w.u by linarith [hw.ua]]
    linarith only [hw.ia,ew], by
    rw [show z.v = 1-w.v by linarith [hw.va]]
    linarith only [hw.ja,ew']⟩
  have hx : u.heads + v.heads = 2 := by unfold Piece.heads; linarith [hu.ua,hu.va]
  have hy : w.heads + z.heads = 2 := by unfold Piece.heads; linarith [hw.ua,hw.va]
  have first := Piece.count ha hb U W hq ht (by omega) h nC ee
  have second := Piece.count ha hb V Z hq ht (by omega) g
    (nD.trans (sub_eq_add_neg _ _)) (by omega)
  have hu1 : u.heads = 1 := by omega
  have hv1 : v.heads = 1 := by omega
  have := first.2 hu1
  have := second.2 hv1
  have hw1 : w.heads = 1 := by omega
  have hz1 : z.heads = 1 := by omega
  have : e = 0 := by omega
  rw [this] at nC nD g h
  rw [neg_zero, shift_zero] at g
  rw [shift_zero] at h
  rw [add_zero] at nC
  rw [sub_zero] at nD
  by_cases hl : u.u = 1
  · exact orient a b c d hu hw U V W Z hu1 hw1 hl nA nB nC nD h g
  have := hu.fst.up
  have := hu.fst.us
  have := hu.ua
  exact orient a b c d hu.swap hw.swap V U Z W hv1 hz1 (by omega) nB nA nD nC g h

end BDR.Lower
