import BDR.Lower.ExactCounts

/-!
# Changes of the two coordinate sums

After the counts have been fixed, products of counts cancel when
comparing two cuts. Consecutive inequalities then bound the change
of a single line. At the end we must still allow the defect of the
reference path, since only the two reference paths together balance.
-/
namespace BDR.Lower
open Multiset

def totalChange (s r : Selection) := s.1.sum - r.1.sum + (s.2.sum - r.2.sum)

theorem Fixed.diff {s r : Selection} (h : Fixed s r) (o : ℤ) :
    area o s = area o r + totalChange s r := by
  rw [area_at,area_at,h.y,h.x,totalChange]
  ring

theorem opposite_diff {s t r q : Selection} (e : s+t = r+q) :
    totalChange t q = -totalChange s r := by
  have a := congrArg (fun z => z.1.sum) e
  have b := congrArg (fun z => z.2.sum) e
  simp only [Prod.fst_add,Prod.snd_add,sum_add] at a b
  unfold totalChange
  omega

namespace Plan
variable (p : Plan) (a : Layout)
def changeX (i : ℕ) := (a.X i).sum - (p.A₀.X i).sum
def changeY (i : ℕ) := (a.Y i).sum - (p.A₀.Y i).sum
def running (i : ℕ) := pref i (p.changeX a) + pref i (p.changeY a)

theorem running_step (i : ℕ) :
    p.running a (i+1) = p.running a i + p.changeX a i + p.changeY a i := by
  rw [running,running,pref_step,pref_step]
  omega

namespace Validated
variable {p : Plan} {a b : Layout} (h : p.Validated a b p.g) (e : p.ExactCounts a)
include h e

theorem prefix_change {i : ℕ} (hi : i ≤ p.f+1) :
    totalChange (a.before i) (p.A₀.before i) = p.running a i := by
  have u : pref i a.P = pref i p.A₀.P :=
    pref_eq (fun _ hj => (h.same_probes e (by omega)).1)
  unfold running changeX changeY
  simp only [totalChange,Groups.before,Groups.rows,Groups.cols,u,sum_add,mass_pref,pref_sub]
  omega

theorem areaA {i : ℕ} (hi : i ≤ p.f+1) :
    area 0 (a.before i) = p.gainA p.reference i + p.running a i := by
  rw [(e.before i hi).diff,p.a_defect hi,h.prefix_change e hi]

theorem areaB {i : ℕ} (hi : i ≤ p.f) :
    area p.start (b.turn i) = p.gainB p.reference i - (p.running a i + p.changeX a i) := by
  have u := h.sum_turn hi
  have z : totalChange (a.turn i) (p.A₀.turn i) = p.running a i+p.changeX a i := by
    rw [← h.prefix_change e (Nat.le_succ_of_le hi)]
    simp only [totalChange,Groups.turn,Groups.before,sum_add,changeX]
    omega
  rw [((e.turn i hi).other u).diff,p.b_defect hi,opposite_diff u,z,sub_eq_add_neg]

theorem running_lower {i : ℕ} (hi : i ≤ p.f+1) :
    -p.g-p.budget ≤ p.running a i := by
  have v := h.A.cut (a.before_le hi)
  rw [h.areaA e hi] at v
  have := abs_le.mp (p.gainA_bound hi)
  omega

theorem running_upper {i : ℕ} (hi : i ≤ p.f) :
    p.running a i + p.changeX a i ≤ p.g+p.budget := by
  have v := h.B.cut (b.turn_before (Nat.lt_succ_of_le hi))
  rw [h.areaB e hi] at v
  have := abs_le.mp (p.gainB_bound hi)
  omega

theorem lineX {i : ℕ} (hi : i ≤ p.f) : p.changeX a i ≤ p.E := by
  have := h.running_lower e (Nat.le_succ_of_le hi)
  have := h.running_upper e hi
  have := p.enough
  have := p.base
  have := p.gp
  rw [E]
  omega

theorem lineY {i : ℕ} (hi : i ≤ p.f) : -p.E ≤ p.changeY a i := by
  have l := h.running_lower e (i := i+1) (Nat.succ_le_succ hi)
  rw [running_step] at l
  have := h.running_upper e hi
  have := p.enough
  have := p.base
  have := p.gp
  rw [E]
  omega

theorem joint : Coupled (p.f+1) p.E (p.changeX a) (p.changeY a) := by
  apply coupled_with_error (by have := p.Ebig; omega)
    (fun _ hi => h.lineX e (Nat.le_of_lt_succ hi)) (fun _ hi => h.lineY e (Nat.le_of_lt_succ hi))
  change |p.running a (p.f+1)| ≤ p.E
  have v := h.A.total
  rw [h.areaA e le_rfl] at v
  have u := abs_le.mp (p.gainA_bound (i := p.f+1) le_rfl)
  rw [abs_le,E]
  omega

end Validated
end Plan
end BDR.Lower
