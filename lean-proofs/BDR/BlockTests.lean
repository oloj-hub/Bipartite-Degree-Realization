import BDR.BlockData
import BDR.BlockMaximum

/-!
Each source block asks for every target block in a range. The two
endpoint labels certify the limits of the range in the original grades.
For every rank in the source we test all local minima of the penalty
on that whole interval. At least one such minimum exists.
-/
open Finset
namespace BDR.Sharp

variable {n m : ℕ} {d : Fin n → ℕ}

@[mk_iff check_iff] structure Check (d : Fin n → ℕ) (i j : Grade m) (A B : Data n m) : Prop where
  ord : A.lo ≤ A.hi
  order : A.p ≤ A.q
  bounds : A.L ≤ A.U
  first : i = 0 → A.lo = 0 ∧ 2 * exc d A.R A.a.val A.e.val A.hi 0 = ∑ v, d v
  last : i = Fin.last m → A.hi = Fin.last n ∧ A.a.val = 0 ∧ A.e.val = 0
  next : i.val + 1 = j.val → A.hi.val + 1 = B.lo.val ∧
    ProfileLink d B.lo B.hi B.R B.a.val B.e.val A.a.val A.e.val
  left : j = A.p → A.L = B.lo
  right : j = A.q → A.U = B.hi
  row : A.p ≤ j → j ≤ A.q → ∀ y x : Grade n,
    A.lo ≤ y → y ≤ A.hi → B.lo ≤ x → x ≤ B.hi →
    Peak A.L A.U x y (geCnt d B.R B.a.val x) (cnt d B.R B.a.val x) →
    2 * (x.val * y.val + exc d B.R B.a.val B.e.val B.hi x + excess d univ y.val) ≤
      (∑ v, d v) + 2 * exc d A.R A.a.val A.e.val A.hi y

set_option synthInstance.maxSize 1024 in
instance (d : Fin n → ℕ) (i j : Grade m) (A B : Data n m) : Decidable (Check d i j A B) := by
  rw [check_iff]
  unfold ProfileLink Peak
  infer_instance

def blockTests (d : Fin n → ℕ) (m : ℕ) : Tests m (BLabel d m) where
  ask _ A j := decide (A.val.p ≤ j ∧ j ≤ A.val.q)
  check i A j B := decide (Check d i j A.val B.val)

theorem block_row_iff {s : Finset (Fin n)} (hs : (∑ v ∈ s, d v) = ∑ v ∈ sᶜ, d v)
    (i j : ℕ) :
    2 * (j * i + excess d s j + excess d univ i) ≤ (∑ v, d v) + 2 * excess d s i ↔
    j * i + excess d s j + excess d sᶜ i ≤ ∑ v ∈ s, d v := by
  have h := sum_add_sum_compl s d
  have he : excess d s i + excess d sᶜ i = excess d univ i :=
    sum_add_sum_compl s (fun v => d v - i)
  omega

end BDR.Sharp
