import BDR.Lower.OldPaths

/-!
# Separating the two inherited column counts

It is unnecessary to decide which board takes almost all the lower
path. Its total length is divisible by the modulus. So as soon as
one board gets few of its columns, both counts are near multiples.
-/
namespace BDR.Lower
open Multiset

theorem near_split {u v d e : ℤ} (a : 0 ≤ u) (b : 0 ≤ v) (t : d ∣ u+v)
    (l : u ≤ e ∨ v ≤ e) : Near d u e ∧ Near d v e := by
  rcases l with h|h
  · exact ⟨Near.nonneg a h, u+v,t,by rw [abs_le]; omega⟩
  · exact ⟨⟨u+v,t,by rw [abs_le]; omega⟩,Near.nonneg b h⟩

namespace Plan

def OldParts (p : Plan) (c : Wing) (z : Layout) : Prop :=
  ∃ l u v, z.Y c.old = l+(u+v) ∧ l ≤ p.lower c ∧ u ≤ p.upper c ∧ v ≤ p.centers c.old ∧
    Near (p.modulus c.fresh) (num l) (p.R^2)

variable {p : Plan} {c : Wing} {a b : Layout} {o : ℤ}

theorem Reading.few_lower (r : p.Reading c a o) {s : Bag} (a₁ : s ≤ a.Y c.old)
    (l : s ≤ p.lower c) (e : p.ceiling c < c.η*yAt (c.start a)) :
    num s ≤ p.R^2 := by
  have k : s ≤ (c.body a).2 := by
    rw [c.cols r.rank.lt]
    exact a₁.trans (le_add_right _ _)
  have t := r.win.start_cost k
  have v := c.credit_le (u := yAt (c.start a)) (r := s) (m := -1) (fun x hx => by
    have h := p.lower_height c (mem_of_le l hx)
    rw [mul_sub]
    omega)
  linarith only [v,t,r.initial]

theorem Validated.old_parts (h : p.Validated a b p.g) (x : p.Reading c a 0)
    (y : p.Reading c b p.start) : p.OldParts c a ∧ p.OldParts c b := by
  have e := h.sum_Y x.rank.old.le
  rw [p.old_paths c x.rank] at e
  obtain ⟨l,i,m,j,u,v,A,B⟩ := divide e
  have k : l ≤ p.lower c := (le_add_right _ _).trans_eq u
  have q : m ≤ p.lower c := (le_add_left _ _).trans_eq u
  have s : num l ≤ p.R^2 ∨ num m ≤ p.R^2 := by
    have w := h.mean x.rank
    rcases lt_or_ge (p.ceiling c) (c.η*yAt (c.start a)) with t|t
    · exact .inl (x.few_lower (by rw [A]; exact le_add_right _ _) k t)
    · exact .inr (y.few_lower (by rw [B]; exact le_add_right _ _) q (by omega))
  have t : p.modulus c.fresh ∣ num l + num m := by
    rw [← num_add,u]
    exact p.lower_dvd c
  have z := near_split (num_nn _) (num_nn _) t s
  obtain ⟨u₁,v₁,u₂,v₂,f,g,rfl,rfl⟩ := divide v
  exact ⟨⟨l,u₁,v₁,A,k,(le_add_right _ _).trans_eq f,(le_add_right _ _).trans_eq g,z.1⟩,
    ⟨m,u₂,v₂,B,q,(le_add_left _ _).trans_eq f,(le_add_left _ _).trans_eq g,z.2⟩⟩

theorem across_approx (p : Plan) (i : ℕ) (y : ℤ) {s : Bag}
    (h : s ≤ p.across i y) : |s.sum-num s*y| ≤ p.g*p.lag i := by
  obtain ⟨a,b,u,v,rfl⟩ := parts h
  have e := p.long i
  have := p.Sp
  obtain ⟨m,l,_,rfl⟩ := fromCopies (by omega) u
  obtain ⟨n,k,n₀,rfl⟩ := fromCopies (by omega) v
  simp only [sum_add,mass_copies l,mass_copies k,num_add,num_copies l,num_copies k]
  have g : 0 ≤ p.g := by have := p.gp; omega
  rw [show m*y+n*(y+p.g)-(m+n)*y = p.g*n by ring,abs_of_nonneg (mul_nonneg g k)]
  exact mul_le_mul_of_nonneg_left n₀ g

end Plan
end BDR.Lower
