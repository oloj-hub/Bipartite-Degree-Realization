import BDR.Lower.Frames

/-!
# Accounting for an arbitrary allocation

A piece records the number of anchors, helpers and padding vertices
of each kind assigned to a particular rectangle, together with the
selected original margins. We need not distinguish identical copies.
-/
namespace BDR.Lower
open Multiset

def axis (Q T k s : ℤ) (a b : Tip) (p : Batch) :=
  a.top Q T + b.top Q T + p.code T k s + copies (2*Q-2*(1+T)-num p.all) 1

structure Piece where
  u : ℤ
  v : ℤ
  i : ℤ
  j : ℤ
  n : ℤ
  old : Batch

namespace Piece
variable {Q T k s : ℤ} {a b : Tip} {p : Batch} {m m' : Piece}

def heads (m : Piece) := m.u + m.v
def head (Q T : ℤ) (a b : Tip) (m : Piece) :=
  a.stock Q T m.u m.i + b.stock Q T m.v m.j

def data (Q T k s : ℤ) (a b : Tip) (m : Piece) :=
  m.head Q T a b + m.old.code T k s + copies m.n 1

structure Valid (T : ℤ) (m : Piece) : Prop where
  up : 0 ≤ m.u
  us : m.u ≤ 1
  vp : 0 ≤ m.v
  vs : m.v ≤ 1
  ip : 0 ≤ m.i
  il : m.i ≤ T
  jp : 0 ≤ m.j
  jl : m.j ≤ T
  np : 0 ≤ m.n

structure Along (T : ℤ) (p : Batch) (m m' : Piece) : Prop where
  fst : m.Valid T
  snd : m'.Valid T
  ua : m.u+m'.u = 1
  va : m.v+m'.v = 1
  ia : m.i+m'.i = T
  ja : m.j+m'.j = T
  orig : p.Split m.old m'.old

theorem Along.swap (h : Along T p m m') : Along T p m' m :=
  ⟨h.snd,h.fst,(add_comm _ _).trans h.ua,(add_comm _ _).trans h.va,
   (add_comm _ _).trans h.ia,(add_comm _ _).trans h.ja,h.orig.flip⟩

theorem padroom (ha : a.Good Q T) (hn : num p.all ≤ T) :
    Q ≤ 2*Q-2*(1+T)-num p.all := by
  have := ha.capacity
  have := ha.Tpos
  omega

theorem split {x y : Bag} (ha : a.Good Q T) (hn : num p.all ≤ T)
    (e : x+y = axis Q T k s a b p) :
    ∃ m m' : Piece, Along T p m m' ∧ x = m.data Q T k s a b ∧ y = m'.data Q T k s a b := by
  have ht := ha.Tpos.le
  have hp := padroom ha hn
  have hq := ha.capacity
  obtain ⟨X,l,Y,l',hXY,hl,rfl,rfl⟩ := divide e
  obtain ⟨F,c,G,d,hFG,ho,rfl,rfl⟩ := divide hXY
  obtain ⟨r,r',hr,rfl,rfl⟩ := Batch.split_code ho
  obtain ⟨A,B,C,D,hA,hB,rfl,rfl⟩ := divide hFG
  obtain ⟨a₁,b₁,a₂,b₂,h₁,h₂,rfl,rfl⟩ := divide hA
  obtain ⟨a₃,b₃,a₄,b₄,h₃,h₄,rfl,rfl⟩ := divide hB
  obtain ⟨u,u',hu,hu',eu,rfl,rfl⟩ := divideCopies (by decide) h₁
  obtain ⟨i,i',hi,hi',ei,rfl,rfl⟩ := divideCopies ht h₂
  obtain ⟨v,v',hv,hv',ev,rfl,rfl⟩ := divideCopies (by decide) h₃
  obtain ⟨j,j',hj,hj',ej,rfl,rfl⟩ := divideCopies ht h₄
  obtain ⟨n,n',hn,hn',_,rfl,rfl⟩ := divideCopies (by omega) hl
  refine ⟨⟨u,v,i,j,n,r⟩,⟨u',v',i',j',n',r'⟩,⟨?_,?_,eu,ev,ei,ej,hr⟩,rfl,rfl⟩
  · exact ⟨hu, by dsimp; omega,
      hv, by dsimp; omega, hi, by dsimp; omega, hj, by dsimp; omega, hn⟩
  · exact ⟨hu', by dsimp; omega, hv', by dsimp; omega,
      hi', by dsimp; omega, hj', by dsimp; omega, hn'⟩

theorem num_data (Q k s : ℤ) (a b : Tip) (h : m.Valid T) :
    num (m.data Q T k s a b) = m.heads + m.i + m.j + num m.old.all + m.n := by
  simp only [data, head, num_add, Batch.num_code, num_copies h.np, Tip.num_stock _ _ _ h.up h.ip,
    Tip.num_stock _ _ _ h.vp h.jp, heads]
  ring

/-- Remove one unit for each vertex, the large anchor term and the four
label digits. The remainder involves only the original problem size. -/
def rest (T k s : ℤ) (a b : Tip) (m : Piece) :=
  m.i*(T+a.target) + m.j*(T+b.target) - m.u*a.fee - m.v*b.fee +
    (m.old.code T k s).sum - num m.old.all

theorem sum_data (Q k s : ℤ) (a b : Tip) (h : m.Valid T) :
    (m.data Q T k s a b).sum = num (m.data Q T k s a b) + m.heads*(Q-1)
      + (m.i-m.u*T)*a.label + (m.j-m.v*T)*b.label + m.rest T k s a b := by
  rw [num_data _ _ _ _ _ h]
  simp only [data, head, heads, rest, sum_add, mass_copies h.np, Tip.sum_stock _ _ _ h.up h.ip,
    Tip.sum_stock _ _ _ h.vp h.jp]
  ring

theorem small_rest (h : m.Valid T) (ha : a.Good Q T) (hb : b.Good Q T)
    (hn : num m.old.all ≤ T) (hu : ∀ x ∈ m.old.code T k s, 1 ≤ x ∧ x ≤ 4*T) :
    -10*T^2 ≤ m.rest T k s a b ∧ m.rest T k s a b ≤ 10*T^2 := by
  have top := mass_le (s := m.old.code T k s) (z := 4*T) (fun x hx => (hu x hx).2)
  have bot := le_mass (s := m.old.code T k s) (z := 1) (fun x hx => (hu x hx).1)
  rw [Batch.num_code] at top bot
  have ht := ha.Tpos
  have aa := mul_le_mul h.il (add_le_add (le_refl T) ha.small.le)
    (add_nonneg ht.le ha.size) ht.le
  have bb := mul_le_mul h.jl (add_le_add (le_refl T) hb.small.le)
    (add_nonneg ht.le hb.size) ht.le
  unfold rest
  constructor
  · linarith [mul_nonneg h.ip (add_nonneg ht.le ha.size),
      mul_nonneg h.jp (add_nonneg ht.le hb.size),
      mul_le_mul h.us ha.low.le ha.free zero_le_one, mul_le_mul h.vs hb.low.le hb.free zero_le_one,
      mul_le_mul_of_nonneg_left (show 1 ≤ T by omega) ht.le]
  · linarith [num_nn m.old.all, mul_nonneg h.up ha.free, mul_nonneg h.vp hb.free,
      mul_le_mul_of_nonneg_right hn ht.le, sq_nonneg T]

end Piece

theorem axis_join {Q T k s : ℤ} {a b : Tip} {p u v : Batch} (ha : a.Good Q T)
    (hn : num p.all ≤ T) (h : p.Split u v) :
    axis Q T k s a b p = a.line Q T k s u + b.line Q T k s v := by
  have hm := num_le h.sub
  have hm' := num_le h.flip.sub
  have hp : 2*Q-2*(1+T)-num p.all = Tip.pad Q T u + Tip.pad Q T v := by
    rw [← h.all_add, num_add, Tip.pad, Tip.pad]
    ring
  unfold axis Tip.line
  rw [hp, copies_add (Tip.pad_nn ha (hm.trans hn)) (Tip.pad_nn ha (hm'.trans hn)),
    ← h.join]
  ac_rfl

end BDR.Lower
