import BDR.Lower.Sandwich

/-!
# Recording prescribed occurrences

A batch has two prescribed parts and one freely assignable part.
The row transformation adds the charge, the column transformation
subtracts it. Thus both sorts of pins enter the balance with the same sign.
-/
namespace BDR.Lower
open Multiset

structure Batch where
  a : Bag
  b : Bag
  f : Bag

namespace Batch

def all (p : Batch) := p.a + p.b + p.f
def fee (k : ℤ) (p : Batch) := num p.a + k*num p.b

def code (T k s : ℤ) (p : Batch) :=
  shift (1+T+s) p.a + shift (1+T+s*k) p.b + shift (1+T) p.f

structure Split (p u v : Batch) : Prop where
  a : u.a+v.a = p.a
  b : u.b+v.b = p.b
  f : u.f+v.f = p.f

variable {p u v : Batch} {T k s : ℤ}

theorem Split.flip (h : p.Split u v) : p.Split v u :=
  ⟨(add_comm _ _).trans h.a, (add_comm _ _).trans h.b, (add_comm _ _).trans h.f⟩

theorem Split.all_add (h : p.Split u v) : u.all+v.all = p.all := by
  unfold all
  rw [← h.a, ← h.b, ← h.f]
  ac_rfl

theorem Split.sub (h : p.Split u v) : u.all ≤ p.all :=
  (le_add_right _ _).trans_eq h.all_add

theorem Split.fee_add (h : p.Split u v) (k : ℤ) : u.fee k + v.fee k = p.fee k := by
  unfold fee
  rw [← h.a, ← h.b, num_add, num_add]
  ring

theorem fee_nn (hk : 0 ≤ k) (p : Batch) : 0 ≤ p.fee k :=
  add_nonneg (num_nn _) (mul_nonneg hk (num_nn _))

theorem Split.fee_le (h : p.Split u v) (hk : 0 ≤ k) : u.fee k ≤ p.fee k := by
  rw [← h.fee_add]
  exact le_add_of_nonneg_right (fee_nn hk _)

theorem Split.join (h : p.Split u v) (T k s : ℤ) :
    u.code T k s + v.code T k s = p.code T k s := by
  unfold code
  rw [← h.a, ← h.b, ← h.f, shift_add, shift_add, shift_add]
  ac_rfl

@[simp] theorem num_code (T k s : ℤ) (p : Batch) : num (p.code T k s) = num p.all := by
  simp [all,code]

theorem sum_code (T k s : ℤ) (p : Batch) :
    (p.code T k s).sum = num p.all*(1+T) + p.all.sum + s*p.fee k := by
  simp only [code, sum_add, mass_shift, fee, all, num_add]
  ring

theorem split_code {x y : Bag} (h : x+y = p.code T k s) :
    ∃ u v : Batch, p.Split u v ∧ x = u.code T k s ∧ y = v.code T k s := by
  obtain ⟨l,m,l',m',hl,hm,rfl,rfl⟩ := divide h
  obtain ⟨a,b,a',b',ha,hb,rfl,rfl⟩ := divide hl
  obtain ⟨r,r',hr,rfl,rfl⟩ := divideMap ha
  obtain ⟨s₁,s₂,hs,rfl,rfl⟩ := divideMap hb
  obtain ⟨t,t',ht,rfl,rfl⟩ := divideMap hm
  exact ⟨⟨r,s₁,t⟩,⟨r',s₂,t'⟩,⟨hr,hs,ht⟩,rfl,rfl⟩

theorem sub_code {x : Bag} (h : x ≤ p.code T k s) :
    ∃ u v : Batch, p.Split u v ∧ x = u.code T k s := by
  obtain ⟨y, hy⟩ := Multiset.le_iff_exists_add.mp h
  obtain ⟨u,v,q,e,_⟩ := split_code hy.symm
  exact ⟨u,v,q,e⟩

theorem lift_sub {x : Bag} (h : x ≤ p.all) :
    ∃ u v : Batch, p.Split u v ∧ x = u.all := by
  obtain ⟨y,hy⟩ := Multiset.le_iff_exists_add.mp h
  obtain ⟨l,m,l',m',hl,hm,rfl,rfl⟩ := divide hy.symm
  obtain ⟨a,b,a',b',ha,hb,rfl,rfl⟩ := divide hl
  exact ⟨⟨a,b,m⟩,⟨a',b',m'⟩,⟨ha,hb,hm⟩,rfl⟩

theorem range (hk : 1 ≤ k) (hT : k < T) (hs : s = 1 ∨ s = -1)
    (h : ∀ x ∈ p.all, 0 ≤ x ∧ x ≤ T) :
    ∀ x ∈ p.code T k s, 1 ≤ x ∧ x ≤ 4*T := by
  intro x hx
  rcases mem_add.mp hx with q | q
  · rcases mem_add.mp q with a | b
    · obtain ⟨z,hz,rfl⟩ := mem_map.mp a
      have := h z (mem_add.mpr (.inl (mem_add.mpr (.inl hz))))
      omega
    · obtain ⟨z,hz,rfl⟩ := mem_map.mp b
      have := h z (mem_add.mpr (.inl (mem_add.mpr (.inr hz))))
      rcases hs with rfl | rfl <;> simp <;> omega
  · obtain ⟨z,hz,rfl⟩ := mem_map.mp q
    have := h z (mem_add.mpr (.inr hz))
    omega

end Batch

/-- The two lists of original margins, separated according to their pins. -/
structure Pool where
  row : Batch
  col : Batch

namespace Pool

def red (p : Pool) := num p.row.a + num p.col.a
def blue (p : Pool) := num p.row.b + num p.col.b
def key (p : Pool) := p.red + 1
def charge (p : Pool) := p.red + p.key * p.blue

theorem red_nn (p : Pool) : 0 ≤ p.red := add_nonneg (num_nn _) (num_nn _)
theorem blue_nn (p : Pool) : 0 ≤ p.blue := add_nonneg (num_nn _) (num_nn _)
theorem key_pos (p : Pool) : 1 ≤ p.key := by unfold key; have := p.red_nn; omega
theorem red_le (p : Pool) : p.red ≤ p.charge :=
  le_add_of_nonneg_right (mul_nonneg (by have := p.key_pos; omega) p.blue_nn)
theorem charge_nn (p : Pool) : 0 ≤ p.charge := p.red_nn.trans p.red_le

theorem total (p : Pool) : p.row.fee p.key + p.col.fee p.key = p.charge := by
  unfold Batch.fee charge red blue
  ring

/-- A charge of exactly red forces every prescribed occurrence. -/
theorem recover {p : Pool} {r c r' c' : Batch}
    (hr : p.row.Split r r') (hc : p.col.Split c c')
    (h : r.fee p.key + c.fee p.key = p.red) :
    r.a = p.row.a ∧ c.a = p.col.a ∧ r.b = 0 ∧ c.b = 0 ∧
    r'.a = 0 ∧ c'.a = 0 ∧ r'.b = p.row.b ∧ c'.b = p.col.b := by
  have h₁ : p.key * (num r.b + num c.b) + (num r.a + num c.a) = p.red := by
    unfold Batch.fee at h
    linarith
  have h₂ : num r.b + num c.b = 0 := by
    have hb := add_nonneg (num_nn r.b) (num_nn c.b)
    by_contra hne
    have hlt := mul_le_mul_of_nonneg_left (show 1 ≤ num r.b + num c.b by omega)
      (show 0 ≤ p.key by have := p.key_pos; omega)
    have hk : p.key = p.red+1 := rfl
    linarith [num_nn r.a, num_nn c.a]
  have zr := of_num_zero (s := r.b) (by have := num_nn r.b; have := num_nn c.b; omega)
  have zc := of_num_zero (s := c.b) (by have := num_nn r.b; have := num_nn c.b; omega)
  rw [h₂, mul_zero, zero_add, red, ← hr.a, ← hc.a, num_add, num_add] at h₁
  have z₁ := of_num_zero (s := r'.a) (by have := num_nn r'.a; have := num_nn c'.a; omega)
  have z₂ := of_num_zero (s := c'.a) (by have := num_nn r'.a; have := num_nn c'.a; omega)
  rw [← hr.a, ← hc.a, ← hr.b, ← hc.b, z₁,z₂,zr,zc]
  simp

end Pool
end BDR.Lower
