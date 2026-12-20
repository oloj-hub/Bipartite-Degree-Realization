import BDR.TMSubsets

/-! # Testing the conditions on a proposed allocation -/

namespace BDR.Machine
open Finset Sharp

variable {E : Env} {n : E → ℕ} {d : ∀ i, Fin (n i) → ℕ}
  {B R : ∀ i, Finset (Fin (n i))}

private theorem packetCheck (h : Degrees E d) (u : Mask E B) (v : Mask E R)
    {t : ∀ i, Finset (Fin (packetLimit (n i)))} (a : Mask E t)
    {x y : ∀ i, Fin (packetLimit (n i)) → Fin (n i)} (b : Indices E x) (c : Indices E y) :
    Check E (fun i => (t i).Nonempty ∧
      (∀ j ∈ t i, x i j ∈ B i ∧ x i j ∈ R i ∧ y i j ∈ B i ∧ y i j ∉ R i ∧
        d i (x i j) ≠ d i (y i j)) ∧
      (∀ j ∈ t i, ∀ k ∈ t i, j < k →
        max (d i (x i j)) (d i (y i j)) < min (d i (x i k)) (d i (y i k))) ∧
      ∑ j ∈ t i, d i (x i j) = ∑ j ∈ t i, d i (y i j)) := by
  have m := h.count.packetLimit
  refine (a.nonempty m).and (Check.and ?_ (Check.and ?_ ?_))
  · apply m.allFin
    intro D r j hj
    have f := (b.pull r).get hj
    have g := (c.pull r).get hj
    have p := h.pull r
    exact ((a.pull r).mem hj).imp (((u.pull r).mem f).and (((v.pull r).mem f).and
      (((u.pull r).mem g).and (((v.pull r).mem g).not.and
        (((p.atIndex f).eq (p.atIndex g)).not)))))
  · apply m.allFin
    intro D r j hj
    apply ((a.pull r).mem hj).imp
    apply (m.pull r).allFin
    intro F s k hk
    let q := r.thenDo s
    have f := b.pull q
    have g := c.pull q
    have p := h.pull q
    have l := (p.atIndex (f.get (hj.pull s))).max (p.atIndex (g.get (hj.pull s)))
    have z := (p.atIndex (f.get hk)).min (p.atIndex (g.get hk))
    exact ((a.pull q).mem hk).imp (((hj.pull s).lt hk).imp (l.lt z))
  · exact (a.sum m (fun i j => d i (x i j))
      (fun r _ hj => (h.pull r).atIndex ((b.pull r).get hj))).eq
      (a.sum m (fun i j => d i (y i j))
        (fun r _ hj => (h.pull r).atIndex ((c.pull r).get hj)))

theorem Degrees.packet (h : Degrees E d) (budget : ShortLists E n) (u : Mask E B)
    (v : Mask E R) : Check E (fun i => HasSmallPacket (d i) (B i) (R i)) := by
  have arr := h.packetArrays budget
  unfold HasSmallPacket
  apply (h.packetMasks budget).any
  intro D r t ht
  apply (arr.pull r).any
  intro F s x hx
  apply (arr.pull (r.thenDo s)).any
  intro G p y hy
  let q := (r.thenDo s).thenDo p
  have a : Mask D t := ht
  have b : Indices F x := hx
  exact packetCheck (h.pull q) (u.pull q) (v.pull q) (a.pull (s.thenDo p)) (b.pull p) hy

theorem Degrees.listed (h : Degrees E d) (budget : ShortLists E n) (u : Mask E B)
    (v : Mask E R) : Check E (fun i => Listed (d i) (B i) (R i)) := by
  unfold Listed
  refine (v.subset u h.count).and (Check.and ?_ (h.packet budget u v).not)
  apply h.count.allFin
  intro D r x hx
  apply ((u.pull r).mem hx).imp
  apply (h.count.pull r).allFin
  intro F p y hy
  let q := r.thenDo p
  have f := h.pull q
  have g := v.pull q
  exact (g.mem hy).imp (((f.atIndex (hx.pull p)).eq (f.atIndex hy)).imp
    (((hx.pull p).lt hy).imp (g.mem (hx.pull p))))

end BDR.Machine
