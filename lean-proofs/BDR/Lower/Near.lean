import BDR.Lower.MiddleCut

/-!
# Accounting for multiples with a bounded remainder

Near D x e means that removing a multiple of D from x leaves a
remainder of absolute value at most e. The remainder may have either
sign. We will add the errors for whole bags of occurrences.
-/
namespace BDR.Lower
open Multiset

def Near (D x e : ℤ) : Prop := ∃ q, D ∣ q ∧ |x-q| ≤ e

namespace Near
variable {D x y e f : ℤ}

theorem exact_dvd (h : D ∣ x) : Near D x 0 := ⟨x,h,by simp⟩

theorem small (h : |x| ≤ e) : Near D x e :=
  ⟨0,dvd_zero _,by simpa only [sub_zero] using h⟩

theorem nonneg (h : 0 ≤ x) (u : x ≤ e) : Near D x e :=
  small (by rwa [abs_of_nonneg h])

theorem mono (h : Near D x e) (v : e ≤ f) : Near D x f := by
  obtain ⟨q,u,w⟩ := h
  exact ⟨q,u,w.trans v⟩

theorem add (a : Near D x e) (b : Near D y f) : Near D (x+y) (e+f) := by
  obtain ⟨q,u,v⟩ := a
  obtain ⟨r,m,n⟩ := b
  refine ⟨q+r,dvd_add u m,?_⟩
  rw [abs_le] at v n ⊢
  omega

theorem sub (a : Near D x e) (b : Near D y f) : Near D (x-y) (e+f) := by
  obtain ⟨q,u,v⟩ := a
  obtain ⟨r,m,n⟩ := b
  refine ⟨q-r,dvd_sub u m,?_⟩
  rw [abs_le] at v n ⊢
  omega

theorem mul (a : Near D x e) (b : |y| ≤ f) : Near D (y*x) (f*e) := by
  obtain ⟨q,u,v⟩ := a
  refine ⟨y*q,dvd_mul_of_dvd_right u _,?_⟩
  rw [← mul_sub,abs_mul]
  exact mul_le_mul b v (abs_nonneg _) ((abs_nonneg _).trans b)

theorem mul_right (a : Near D x e) (b : |y| ≤ f) : Near D (x*y) (f*e) := by
  rw [mul_comm x y]
  exact a.mul b

theorem bag {z : Bag} (h : ∀ t ∈ z, Near D t e) : Near D z.sum (num z * e) := by
  induction z using Multiset.induction_on with
  | empty => simp only [sum_zero,num_zero,zero_mul]; exact exact_dvd (dvd_zero _)
  | cons a z ih =>
    have u := h a (mem_cons_self a z)
    have v := ih (fun _ hx => h _ (mem_cons_of_mem hx))
    rw [sum_cons,show num (a ::ₘ z) = 1+num z by simp [num,add_comm],add_mul,one_mul]
    exact u.add v

theorem impossible {L n : ℤ} (a : Near D (n*L) e)
    (u : 1 ≤ n) (v : e < L) (b : n*L+e < D) : False := by
  obtain ⟨q,h,s⟩ := a
  have l : 0 ≤ e := (abs_nonneg _).trans s
  have := le_mul_of_one_le_left (show 0 ≤ L by omega) u
  rw [abs_le] at s
  have := small_multiple h (by rw [abs_lt]; omega)
  omega

end Near
end BDR.Lower
