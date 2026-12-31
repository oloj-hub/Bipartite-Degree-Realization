import BDR.Lower.Chain

/-! # Finite prefixes and allocating their occurrences -/
namespace BDR.Lower
open BDR.Machine Multiset

variable {α : Type} [AddCommMonoid α] {n k : ℕ}

/-- Sum over 0,...,n-1. For bags this is concatenation with multiplicity. -/
def pref (n : ℕ) (f : ℕ → α) := ∑ i ∈ Finset.range n, f i

@[simp] theorem pref_zero (f : ℕ → α) : pref 0 f = 0 := Finset.sum_range_zero _
@[simp] theorem pref_empty (n : ℕ) : pref n (fun _ => (0 : α)) = 0 := by simp [pref]

theorem pref_step (n : ℕ) (f : ℕ → α) : pref (n+1) f = pref n f + f n :=
  Finset.sum_range_succ _ _

theorem pref_head (n : ℕ) (f : ℕ → α) : pref (n+1) f = pref n (fun i => f (i+1)) + f 0 :=
  Finset.sum_range_succ' _ _

theorem pref_cat (n k : ℕ) (f : ℕ → α) :
    pref (n+k) f = pref n f + pref k (fun i => f (n+i)) := Finset.sum_range_add _ _ _

theorem pref_eq {f g : ℕ → α} (h : ∀ i < n, f i = g i) : pref n f = pref n g :=
  Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

theorem pref_zeros {f : ℕ → α} (h : ∀ i < n, f i = 0) : pref n f = 0 :=
  (pref_eq h).trans (pref_empty _)

theorem pref_comm (n k : ℕ) (f : ℕ → ℕ → α) :
    pref n (fun i => pref k (f i)) = pref k (fun j => pref n (fun i => f i j)) :=
  Finset.sum_comm

theorem pref_plus (n : ℕ) (f g : ℕ → α) :
    pref n (fun i => f i+g i) = pref n f + pref n g := Finset.sum_add_distrib

theorem pref_le {f g : ℕ → ℤ} (h : ∀ i < n, f i ≤ g i) : pref n f ≤ pref n g :=
  Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))

theorem pref_const (n : ℕ) (b : ℤ) : pref n (fun _ => b) = n*b := by simp [pref]

theorem pref_bound {f : ℕ → ℤ} {b : ℤ} (h : ∀ i < n, f i ≤ b) : pref n f ≤ n*b :=
  (pref_le h).trans_eq (pref_const n b)

theorem pref_abs {f : ℕ → ℤ} {b : ℤ} (h : ∀ i < n, |f i| ≤ b) : |pref n f| ≤ n*b :=
  (Finset.abs_sum_le_sum_abs _ _).trans (pref_bound h)

theorem pref_nonneg {f : ℕ → ℤ} (h : ∀ i < n, 0 ≤ f i) : 0 ≤ pref n f :=
  Finset.sum_nonneg (fun i hi => h i (Finset.mem_range.mp hi))

theorem pref_vanish {f : ℕ → ℤ} (h : ∀ i < n, 0 ≤ f i) (e : pref n f = 0) :
    ∀ i < n, f i = 0 :=
  fun i hi => (Finset.sum_eq_zero_iff_of_nonneg
    (fun j hj => h j (Finset.mem_range.mp hj))).mp e i (Finset.mem_range.mpr hi)

theorem pref_mul (n : ℕ) (b : ℤ) (f : ℕ → ℤ) :
    pref n (fun i => b*f i) = b*pref n f := (Finset.mul_sum _ _ _).symm

theorem pref_mul' (n : ℕ) (b : ℤ) (f : ℕ → ℤ) :
    pref n (fun i => f i*b) = pref n f * b := (Finset.sum_mul _ _ _).symm

theorem pref_sub (n : ℕ) (f g : ℕ → ℤ) :
    pref n (fun i => f i-g i) = pref n f - pref n g := Finset.sum_sub_distrib _ _

theorem pref_neg (n : ℕ) (f : ℕ → ℤ) :
    pref n (fun i => -f i) = -pref n f := Finset.sum_neg_distrib _

theorem pref_diff (n : ℕ) (f : ℕ → ℤ) :
    pref n (fun i => f (i+1)-f i) = f n-f 0 := Finset.sum_range_sub _ _

theorem pref_dvd {f : ℕ → ℤ} {g : ℤ} (h : ∀ i < n, g ∣ f i) : g ∣ pref n f :=
  Finset.dvd_sum (fun i hi => h i (Finset.mem_range.mp hi))

theorem small_multiple {a b : ℤ} (h : a ∣ b) (u : |b| < a) : b = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by rw [abs_lt] at u; omega)

@[simp] theorem num_pref (n : ℕ) (f : ℕ → Bag) :
    num (pref n f) = pref n (fun i => num (f i)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pref_step,pref_step,num_add,ih]

@[simp] theorem mass_pref (n : ℕ) (f : ℕ → Bag) :
    (pref n f).sum = pref n (fun i => (f i).sum) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pref_step,pref_step,sum_add,ih]

theorem pref_subbag (f : ℕ → Bag) (h : k ≤ n) : pref k f ≤ pref n f := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pref_cat]
  exact le_add_right _ _

theorem pref_part {f : ℕ → Bag} (hi : k < n) : f k ≤ pref n f := by
  apply le_trans _ (pref_subbag f hi)
  rw [pref_step]
  exact le_add_left _ _

theorem mem_pref {f : ℕ → Bag} {x : ℤ} (h : x ∈ pref n f) : ∃ i < n, x ∈ f i := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [pref_step,mem_add] at h
    rcases h with h|h
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    · exact ⟨_,Nat.lt_succ_self _,h⟩

theorem divide_pref {x y : Bag} {f : ℕ → Bag} (h : x+y = pref n f) :
    ∃ a b : ℕ → Bag, (∀ i < n, a i + b i = f i) ∧ x = pref n a ∧ y = pref n b := by
  induction n generalizing x y with
  | zero =>
    rw [pref_zero] at h
    have u := le_antisymm ((le_add_right x y).trans_eq h) (zero_le x)
    have v := le_antisymm ((le_add_left y x).trans_eq h) (zero_le y)
    exact ⟨0,0,by simp [u,v]⟩
  | succ n ih =>
    rw [pref_step] at h
    obtain ⟨u,v,u',v',a,b,rfl,rfl⟩ := divide h
    obtain ⟨p,q,hp,rfl,rfl⟩ := ih a
    have upd (l : ℕ → Bag) (z : Bag) :
        pref (n+1) (Function.update l n z) = pref n l + z := by
      rw [pref_step,Function.update_self,pref_eq
        (show ∀ j < n, Function.update l n z j = l j from fun _ hj => Function.update_of_ne hj.ne _ _)]
    refine ⟨Function.update p n v,Function.update q n v',?_,(upd _ _).symm,(upd _ _).symm⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|r
    · simpa using b
    · simpa [r.ne] using hp j r

end BDR.Lower
