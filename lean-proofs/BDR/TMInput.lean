import BDR.TMStatement
import BDR.TMSum
import Mathlib.Data.Nat.Size

/-! # The input convention and saturated binary decoding -/

namespace BDR.Machine

def delimiters : Stack → ℕ
  | [] => 0
  | none :: x => delimiters x + 1
  | some _ :: x => delimiters x

def expand : Stack → Word
  | [] => []
  | none :: x => false :: expand x
  | some v :: x => true :: v :: expand x

private theorem expand_block (w : Word) (x : Stack) :
    expand (w.map some ++ none::x) = pair w (expand x) := by
  induction w with
  | nil => rfl
  | cons v w ih => exact congrArg (true :: v :: ·) ih

private theorem del_block (w : Word) (x : Stack) :
    delimiters (w.map some ++ none::x) = delimiters x + 1 := by
  induction w <;> simp_all [delimiters]

private theorem expand_serial (l : List Word) :
    expand ((l.map fun w => w.map some ++ [none]).flatten) = vec l := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.map_cons,List.flatten_cons,List.append_assoc,List.singleton_append,
      expand_block,ih,vec_cons]

private theorem del_serial (l : List Word) :
    delimiters ((l.map fun w => w.map some ++ [none]).flatten) = l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.map_cons,List.flatten_cons,List.append_assoc,List.singleton_append,
      del_block,ih,List.length_cons]

theorem expand_length (x : Stack) : (expand x).length ≤ 2*x.length := by
  induction x with
  | nil => simp [expand]
  | cons v x ih => cases v <;> simp [expand] <;> omega

variable {n : ℕ} (d : Fin n → ℕ)

theorem expand_input :
    expand (degreeInput d) = tab (fun v => (d v).bits) := by
  simpa [degreeInput,tab,List.map_ofFn,Function.comp_def]
    using expand_serial (List.ofFn (fun v => (d v).bits))

theorem del_input : delimiters (degreeInput d) = n := by
  simpa [degreeInput,List.map_ofFn,Function.comp_def]
    using del_serial (List.ofFn (fun v => (d v).bits))

theorem input_length (h : ∀ v, d v < n) : (degreeInput d).length ≤ n*(n+1) := by
  unfold degreeInput
  rw [List.length_flatten]
  apply (List.sum_le_card_nsmul _ (n+1) ?_).trans
  · simp
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  have le : (d i).size ≤ n := Nat.size_le.mpr ((h i).trans Nat.lt_two_pow_self)
  simpa [Nat.size_eq_bits_len] using le

/-- Interpret the bits from most significant to least significant. -/
def binary : Word → ℕ
  | [] => 0
  | b :: x => Nat.bit b (binary x)

@[simp] theorem binary_bits (m : ℕ) : binary m.bits = m := by
  induction m using Nat.binaryRec' with
  | zero => rfl
  | bit b m h ih => rw [Nat.bits_append_bit _ _ h, binary, ih]

private theorem sat_bit (b : Bool) (k m : ℕ) :
    min k (2 * min k m + (if b = true then 1 else 0)) = min k (Nat.bit b m) := by
  cases b <;> simp [Nat.bit] <;> omega

theorem Can.binaryMin {E : Env} {x : E → Word} {n : E → ℕ}
    (a : Can E x) (v : Val E n) :
    Val E (fun i => min (n i) (binary (x i))) := by
  have h := Val.iter (fun i t => min (n i) (binary ((x i).drop ((x i).length-t))))
    a.length (by simpa [binary] using Val.const E 0)
    v.small (fun _ _ _ => min_le_left _ _) (by
      intro D r t ht lt prev
      have pos := ((a.pull r).length.sub ht).pred
      have word := (a.pull r).drop pos
      have b := word.head.choose (Val.const D 1) (Val.const D 0)
      have upd := (v.pull r).min (((Val.const D 2).mul prev).add b)
      apply upd.congr
      intro i
      have := lt i
      rw [show (x (r i)).length - (t i + 1) = (x (r i)).length-t i-1 by omega,
        List.drop_eq_getElem_cons (by omega : (x (r i)).length-t i-1 < (x (r i)).length),
        Nat.sub_add_cancel (by omega : 1 ≤ (x (r i)).length-t i)]
      exact sat_bit _ _ _)
  simpa using h

end BDR.Machine
