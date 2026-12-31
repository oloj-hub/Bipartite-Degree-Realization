import BDR.Lower.Segments

/-!
# Sizes and ranges of the groups

Before identifying the two paths, either path can take at most the
whole supply of a group. Also each path keeps its one pinned probe
in every interior gap.
-/
namespace BDR.Lower
open Multiset

theorem Share.keeps {p q : Stock} {x y : Bag} (h : Share p q x y) :
    p.1 ≤ x ∧ q.1 ≤ y := by
  obtain ⟨s,t,_,rfl,rfl⟩ := h
  exact ⟨le_add_right _ _,le_add_right _ _⟩

namespace Plan
variable (p : Plan) {i : ℕ}

theorem xA_count (hi : i ≤ p.f) : num (p.A₀.X i) = p.T+p.V i := by
  have a := (p.a_turn hi).2
  rw [Groups.y_turn,(p.a_before hi).2,top] at a
  omega

theorem xB_count (hp : 0 < i) (hi : i ≤ p.f) :
    num (p.B₀.X i) = p.T+p.V i := by
  cases i with
  | zero => omega
  | succ i =>
    have a := (p.b_turn hp hi).2
    rw [Groups.y_turn,(p.b_before hi).2,low,bottom_next,top] at a
    omega

theorem x_pair (hi : i ≤ p.f) : num (p.A₀.X i+p.B₀.X i) ≤ 2*(p.T+p.V i) := by
  rw [num_add,p.xA_count hi]
  rcases Nat.eq_zero_or_pos i with rfl|v
  · have u : p.B₀.X 0 = 0 := rfl
    rw [u,num_zero,Vzero]
    have := p.sizes
    have := p.gp
    omega
  · rw [p.xB_count v hi]
    omega

theorem probes_num (i : ℕ) : num (p.probes i) = p.g :=
  num_copies (by have := p.gp; omega) _

theorem probe_pair (hi : i < p.f) :
    ∃ n : ℤ, 0 ≤ n ∧ n ≤ 2*p.g ∧ p.A₀.P i+p.B₀.P i = copies n (p.probe i) := by
  have u := p.gp
  simp only [A₀,B₀,pathA,pathB,if_pos hi,probes]
  rcases Nat.eq_zero_or_pos i with rfl|v
  · exact ⟨p.g,by omega,by omega,by simp⟩
  · exact ⟨p.g+p.g,by omega,by omega,by
      rw [if_pos (And.intro v hi),copies_add (by omega) (by omega)]⟩

theorem across_count (i : ℕ) (y : ℤ) : num (p.across i y) = p.K i := by
  have e := p.long i
  have := p.Sp
  rw [across,num_add,num_copies (by omega),num_copies (by omega)]
  omega

theorem yA_count (hi : i < p.f) : num (p.A₀.Y i) = p.w+p.K i := by
  have h := p.A₀.x_block 0 (Nat.lt_succ_self i)
  simp only [Groups.block,seg_single,(p.a_turn hi.le).1,(p.a_after hi).1,
    left_next,right] at h
  omega

theorem yB_count (hi : i < p.f) :
    num (p.B₀.Y i) = p.w + if 0 < i then p.K i else 0 := by
  simp only [B₀,pathB,if_pos hi,gapB,num_add,(p.col_band (p.ref_size.B i hi) i).1]
  split
  · rename_i v
    rw [if_pos v.1,across_count]
  · rename_i u
    rw [if_neg (show ¬ 0 < i by omega),num_zero]

theorem y_pair (hi : i < p.f) :
    num (p.A₀.Y i+p.B₀.Y i) ≤ 2*(p.w+p.K i) := by
  have := p.Sp.le.trans (p.Klarge i)
  rw [num_add,p.yA_count hi,p.yB_count hi]
  split <;> omega

theorem y_range (hi : i < p.f) {x : ℤ} (hx : x ∈ p.A₀.Y i+p.B₀.Y i) :
    p.low i ≤ x ∧ x ≤ p.top i+p.g := by
  have u := p.gp
  have v := p.sizes
  simp only [A₀,B₀,pathA,pathB,if_pos hi,gapA,mem_add] at hx
  rw [low]
  rcases hx with (h|h)|(h|h)
  · have := p.col_level (p.ref_size.A i hi.le) i x h
    omega
  · have q := p.across_band h
    rw [top] at q ⊢
    omega
  · have := p.col_level (p.ref_size.B i hi) i x h
    omega
  · rw [gapB] at h
    split at h
    · have q := p.across_band h
      rw [low] at q
      rw [top]
      omega
    · simp at h

structure Included (z : Layout) : Prop where
  X : ∀ i ≤ p.f, z.X i ≤ p.A₀.X i+p.B₀.X i
  P : ∀ i < p.f, z.P i ≤ p.A₀.P i+p.B₀.P i
  Y : ∀ i < p.f, z.Y i ≤ p.A₀.Y i+p.B₀.Y i
  pin : ∀ i, 0 < i → i < p.f → 1 ≤ num (z.P i)

namespace Validated
variable {p : Plan} {a b : Layout} (h : p.Validated a b p.g)
include h

theorem keeps {i : ℕ} (hp : 0 < i) (hi : i < p.f) :
    1 ≤ num (a.P i) ∧ 1 ≤ num (b.P i) := by
  have u := (h.allot.P i (by omega)).keeps
  simp only [supplyA,supplyB,if_pos hi,if_pos (And.intro hp hi)] at u
  exact ⟨(p.stake_pin i).symm.le.trans (num_le u.1),
    (p.stake_pin i).symm.le.trans (num_le u.2)⟩

theorem includedA : p.Included a :=
  ⟨fun _ hi => (le_add_right _ _).trans_eq (h.sum_X hi),
   fun _ hi => (le_add_right _ _).trans_eq (h.sum_P hi.le),
   fun _ hi => (le_add_right _ _).trans_eq (h.sum_Y hi.le),
   fun _ hp hi => (h.keeps hp hi).1⟩

theorem includedB : p.Included b :=
  ⟨fun _ hi => (le_add_left _ _).trans_eq (h.sum_X hi),
   fun _ hi => (le_add_left _ _).trans_eq (h.sum_P hi.le),
   fun _ hi => (le_add_left _ _).trans_eq (h.sum_Y hi.le),
   fun _ hp hi => (h.keeps hp hi).2⟩

end Validated
end Plan
end BDR.Lower
