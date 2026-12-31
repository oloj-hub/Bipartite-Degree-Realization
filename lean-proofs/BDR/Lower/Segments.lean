import BDR.Lower.RecoverChain

/-!
# Cutting out a consecutive part of each path

The half-open interval [i,j) comprises the groups Y i through Y (j-1)
and the intervening X groups. Its bounding cuts are turn i and before j.
-/
namespace BDR.Lower
open Multiset
variable {i j k : ℕ}

/-- Occurrences in groups numbered i through j-1. -/
def seg (i j : ℕ) (x : ℕ → Bag) := pref (j-i) (fun t => x (i+t))

theorem seg_pref (h : i ≤ j) (x : ℕ → Bag) : pref j x = pref i x + seg i j x := by
  unfold seg
  rw [← pref_cat,Nat.add_sub_of_le h]

theorem seg_single (i : ℕ) (x : ℕ → Bag) : seg i (i+1) x = x i := by
  simp [seg,pref]

theorem seg_split (x : ℕ → Bag) (a : i ≤ j) (b : j ≤ k) :
    seg i k x = seg i j x + seg j k x := by
  apply add_left_cancel (a := pref i x)
  rw [← seg_pref (a.trans b),← add_assoc,← seg_pref a,← seg_pref b]

theorem seg_head (x : ℕ → Bag) (a : i < j) :
    seg i j x = x i + seg (i+1) j x := by
  rw [seg_split x (Nat.le_succ i) a,seg_single]

theorem seg_tail (x : ℕ → Bag) (a : i ≤ j) :
    seg i (j+1) x = seg i j x + x j := by
  rw [seg_split x a (Nat.le_succ j),seg_single]

theorem mem_seg {x : ℕ → Bag} {z : ℤ} (e : z ∈ seg i j x) :
    ∃ t, i ≤ t ∧ t < j ∧ z ∈ x t := by
  obtain ⟨t,ht,u⟩ := mem_pref e
  exact ⟨i+t,by omega,by omega,u⟩

theorem seg_num (i j : ℕ) (x : ℕ → Bag) :
    num (seg i j x) = pref (j-i) (fun t => num (x (i+t))) := num_pref _ _

theorem bound_seg {x : ℕ → Bag} {D K : ℤ}
    (h : ∀ t, i ≤ t → t < j → D*num (x t) ≤ K) :
    D*num (seg i j x) ≤ ((j-i : ℕ) : ℤ)*K := by
  rw [seg_num,← pref_mul]
  exact pref_bound (fun t ht => h (i+t) (by omega) (by omega))

namespace Groups
variable (a : Layout)
def block (i j : ℕ) : Selection := (seg (i+1) j a.X + seg i j a.P, seg i j a.Y)

theorem between (h : i < j) : a.before j = a.turn i + a.block i j := by
  simp only [before,rows,cols,turn,block,Prod.mk_add_mk]
  rw [seg_pref (show i+1 ≤ j from h) a.X,pref_step,seg_pref h.le a.P,seg_pref h.le a.Y]
  congr 1
  ac_rfl

theorem y_block (h : i < j) :
    yAt (a.before j) = yAt (a.turn i) + num (a.block i j).1 := by
  rw [a.between h,yAt_add]

theorem x_block (o : ℤ) (h : i < j) :
    xAt o (a.before j) = xAt o (a.turn i) + num (a.block i j).2 := by
  rw [a.between h,xAt_add]

end Groups

namespace Plan.Validated
variable {p : Plan} {a b : Layout} (h : p.Validated a b p.g)
include h

theorem windowA (u : i < j) (v : j ≤ p.f) :
    Window p.g 0 (a.turn i) (a.before j) (a.block i j) :=
  ⟨a.between u,fun _ e => h.A.cut (e.trans (a.before_le (Nat.le_succ_of_le v)))⟩

theorem windowB (u : i < j) (v : j ≤ p.f) :
    Window p.g p.start (b.turn i) (b.before j) (b.block i j) :=
  ⟨b.between u,fun _ e => h.B.cut (e.trans (b.before_le (Nat.le_succ_of_le v)))⟩

end Plan.Validated
end BDR.Lower
