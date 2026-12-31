import BDR.Lower.AnchorDigits

/-!
# Why each rectangle is a square

The four digits already tell us how many helpers accompany each anchor.
Test all row anchors and their helpers against the padding columns.
Two row anchors demand too much. With one row anchor, at least one
column anchor is needed. The fifth digit now fixes the width.
-/

namespace BDR.Lower.Piece
open Multiset
variable {Q T k e : ℤ} {a b c d : Tip} {r l : Piece}

structure Linked (T : ℤ) (r : Piece) : Prop where
  ok : r.Valid T
  first : r.i = r.u*T
  second : r.j = r.v*T

theorem heads_bounds (h : r.Valid T) : 0 ≤ r.heads ∧ r.heads ≤ 2 := by
  unfold heads
  obtain ⟨_,_,_,_,_⟩ := h
  constructor <;> omega

theorem Linked.size (h : r.Linked T) (Q : ℤ) (a b : Tip) :
    num (r.head Q T a b) = r.heads*(1+T) := by
  simp only [head, num_add, Tip.num_stock _ _ _ h.ok.up h.ok.ip,
    Tip.num_stock _ _ _ h.ok.vp h.ok.jp, heads]
  rw [h.first, h.second]
  ring

theorem Linked.mass (h : r.Linked T) (ha : a.Good Q T) (hb : b.Good Q T) :
    r.heads*(Q+T^2) ≤ (r.head Q T a b).sum := by
  simp only [head, sum_add, Tip.sum_stock _ _ _ h.ok.up h.ok.ip,
    Tip.sum_stock _ _ _ h.ok.vp h.ok.jp, heads]
  rw [h.first, h.second]
  have hh := ha.Tpos.le
  linarith only [mul_nonneg (mul_nonneg h.ok.up hh) ha.size,
    mul_nonneg (mul_nonneg h.ok.vp hh) hb.size,
    mul_le_mul_of_nonneg_left ha.low.le h.ok.up, mul_le_mul_of_nonneg_left hb.low.le h.ok.vp]

theorem head_test (ha : a.Good Q T) (hb : b.Good Q T) (hr : r.Linked T) (hl : l.Linked T)
    (h : Gale (shift e (r.data Q T k 1 a b)) (l.data Q T k (-1) c d))
    (nl : num (l.data Q T k (-1) c d) = Q + e) :
    r.heads * (Q + T^2) ≤
      r.heads * (1+T) * (l.heads*(1+T) + num l.old.all - e) + Q + e
        - l.heads*(1+T) - num l.old.all := by
  have h₀ : r.head Q T a b ≤ r.data Q T k 1 a b :=
    (le_add_right _ _).trans (le_add_right _ _)
  have h₁ : shift e (r.head Q T a b) ≤ shift e (r.data Q T k 1 a b) := map_le_map h₀
  have test := h.cut h₁ (le_add_left (copies l.n 1) _)
  rw [mass_shift, num_shift, hr.size, nl, num_copies hl.ok.np, mass_copies hl.ok.np] at test
  have len : l.heads*(1+T) + num l.old.all + l.n = Q+e := by
    simpa only [data, num_add, Batch.num_code, hl.size, num_copies hl.ok.np] using nl
  rw [show Q+e-l.n = l.heads*(1+T)+num l.old.all by linarith] at test
  linarith only [test, len, hr.mass ha hb]

theorem count (ha : a.Good Q T) (hb : b.Good Q T) (hr : r.Linked T) (hl : l.Linked T)
    (hq : 100*T^2 ≤ Q) (ht : 4 ≤ T) (hn : num l.old.all + 2 ≤ T)
    (h : Gale (shift e (r.data Q T k 1 a b)) (l.data Q T k (-1) c d))
    (nl : num (l.data Q T k (-1) c d) = Q + e) (ee : e = l.heads-r.heads) :
    r.heads ≤ 1 ∧ (r.heads = 1 → 1 ≤ l.heads) := by
  have test := head_test ha hb hr hl h nl
  obtain ⟨_,_⟩ := heads_bounds hr.ok
  obtain ⟨hp,hb'⟩ := heads_bounds hl.ok
  have nn := num_nn l.old.all
  have pos := mul_nonneg hp (show 0 ≤ 1+T by omega)
  constructor
  · by_contra! hn'
    rw [show r.heads = 2 by omega] at test
    have sm : l.heads*(1+T)+num l.old.all-e ≤ 4*T := by
      linarith [mul_le_mul_of_nonneg_right hb' (show 0 ≤ 1+T by omega)]
    have big := mul_le_mul_of_nonneg_left sm (by omega : 0 ≤ 1+T)
    have t := mul_le_mul_of_nonneg_left ht (show 0 ≤ T by omega)
    linarith only [pos, nn, test, big, hq, t, ht, show e ≤ 2 by omega]
  · intro one
    by_contra! none
    have hz : l.heads = 0 := by omega
    rw [one, hz, show e = -1 by omega] at test
    linarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ T by omega)]

/-- Once an anchor is identified, we know the whole non-original part. -/
theorem left_line (hr : r.Linked T) (u : r.u = 1) (v : r.v = 0) (s : ℤ)
    (hn : num (r.data Q T k s a b) = Q) :
    r.data Q T k s a b = a.line Q T k s r.old := by
  rw [num_data _ _ _ _ _ hr.ok, heads, hr.first, hr.second, u,v] at hn
  have p : r.n = Tip.pad Q T r.old := by unfold Tip.pad; linarith
  simp only [data, head, Tip.line, Tip.top, hr.first, hr.second, u, v, p, one_mul,
    zero_mul, Tip.stock, copies, Int.toNat_zero, replicate_zero, add_zero]

theorem right_line (hr : r.Linked T) (u : r.u = 0) (v : r.v = 1) (s : ℤ)
    (hn : num (r.data Q T k s a b) = Q) :
    r.data Q T k s a b = b.line Q T k s r.old := by
  rw [num_data _ _ _ _ _ hr.ok, heads, hr.first, hr.second, u,v] at hn
  have p : r.n = Tip.pad Q T r.old := by unfold Tip.pad; linarith
  simp only [data, head, Tip.line, Tip.top, hr.first, hr.second, u, v, p, one_mul,
    zero_mul, Tip.stock, copies, Int.toNat_zero, replicate_zero, zero_add]

end BDR.Lower.Piece
