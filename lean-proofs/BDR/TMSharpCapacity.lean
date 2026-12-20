import BDR.TMBlockTests
import BDR.BlockCount

/-! # Computing the cube-root capacity and paying for finite enumerations -/

namespace BDR.Machine

private theorem q_le (C n : ℕ) (hn : 2 ≤ n) :
    Sharp.q C n ≤ (n * 2) ^ (3000*C) := by
  have lt : Sharp.r n ≤ Nat.log 2 n :=
    (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Sharp.r_cube_le n)
  have h : 2 ^ Sharp.scale n ≤ n * 2 := by
    rw [Sharp.scale,Nat.pow_succ]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < 2) lt).trans
      (Nat.pow_log_le_self _ (by omega)))
  unfold Sharp.q Sharp.T
  rw [← Nat.mul_assoc,Nat.mul_comm _ (Sharp.scale n),Nat.pow_mul]
  exact Nat.pow_le_pow_left h _

theorem Degrees.blockCapacity {E : Env} {n : E → ℕ} {d : ∀ i, Fin (n i) → ℕ}
    (h : Degrees E d) (C : ℕ) : Val E (fun i => Sharp.capacity C (n i)) := by
  have v := h.count
  have t := (Val.const E C).mul (v.log.root 3 (by decide)).succ
  have ht := (t.pow 5).add (Val.const E 2)
  have size := ((v.small.mul (Poly.const 2)).pow (3000*C)).mono
    (fun i => q_le C _ (h.large i))
  have q := (Val.const E 2).powVar ((Val.const E 3000).mul t) (fun _ => by decide) size
  have w := ((Val.const E 100).mul ht).mul
    (((Val.const E 4).mul (q.add (Val.const E 2))).add (Val.const E 2))
  exact v.min (((Val.const E 4).mul w.succ.succ).sub (Val.const E 1))

/-- The sum over tables pays for the short allocation lists and for
each individual code enumeration. -/
private theorem costs {C b : ℕ} {n : ℕ} {d : Fin n → ℕ} (hn : 2 ≤ n)
    (bound : (∑ m ∈ Finset.range (n+1),
      Fintype.card (Entry.Code m (Sharp.BLabel d m) (Sharp.capacity C n)) ^ 2) *
        n ^ (32 * (Nat.log 2 n + 1)) ≤ 2 ^ (2 ^ (b * Sharp.r n))) :
    n ^ (32 * (Nat.log 2 n + 1)) ≤ envelope b Sharp.r n ∧
    ∀ m ≤ n, Fintype.card (Entry.Code m (Sharp.BLabel d m) (Sharp.capacity C n)) ≤
      envelope b Sharp.r n := by
  let count (m : ℕ) := Fintype.card (Entry.Code m (Sharp.BLabel d m) (Sharp.capacity C n))
  let total := ∑ m ∈ Finset.range (n+1), count m ^ 2
  have le (m : ℕ) (hm : m ≤ n) : count m ≤ total :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Finset.single_le_sum (f := fun j => count j ^ 2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
  have pos : 0 < total := lt_of_lt_of_le (show 0 < count 0 from Fintype.card_pos) (le _ (Nat.zero_le _))
  have w : total * n ^ (32 * (Nat.log 2 n + 1)) ≤ envelope b Sharp.r n :=
    bound.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  exact ⟨(Nat.le_mul_of_pos_left _ pos).trans w,fun m hm =>
    (le m hm).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans w)⟩

theorem blockBudget (C : ℕ) :
    ∃ b, (∀ n, n ≤ envelope b Sharp.r n) ∧
      ∀ {n : ℕ} (d : Fin n → ℕ), 2 ≤ n → (∀ x, d x < n) →
        n ^ (32 * (Nat.log 2 n + 1)) ≤ envelope b Sharp.r n ∧
        ∀ m ≤ n, Fintype.card (Entry.Code m (Sharp.BLabel d m) (Sharp.capacity C n)) ≤
          envelope b Sharp.r n := by
  obtain ⟨b,h⟩ := Sharp.all_codes_bound C 32
  refine ⟨b,?_,fun d hn hd => costs hn (h d hn hd)⟩
  intro n
  by_cases hn : 2 ≤ n
  · exact (Nat.le_self_pow (by positivity : 32*(Nat.log 2 n+1) ≠ 0) _).trans
      (costs hn (h (fun _ => 0) hn (by intro; omega))).1
  · have pos : 0 < envelope b Sharp.r n := by unfold envelope; positivity
    omega

end BDR.Machine
