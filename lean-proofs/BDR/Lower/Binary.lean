import BDR.Lower.Transducer

/-!
# Printing binary degrees

Integer arithmetic in the stack language uses unary counters. For each
degree, start at a zero high part and expose one more low bit at a time.
-/

namespace BDR.Machine
variable {E : Env} {n m : E → ℕ}

theorem Val.quot (a : Val E n) (b : Val E m) (h : ∀ i, 0 < m i) :
    Val E (fun i => n i / m i) := by
  apply Val.cutoff a (fun _ => Nat.div_le_self _ _)
  intro D r t v _
  exact ((v.succ.mul (b.pull r)).le (a.pull r)).iff
    (fun i => (Nat.le_div_iff_mul_le (h (r i))).symm)

theorem Val.rem (a : Val E n) (b : Val E m) (h : ∀ i, 0 < m i) :
    Val E (fun i => n i % m i) :=
  (a.sub (b.mul (a.quot b h))).congr fun i => by have := Nat.mod_add_div (n i) (m i); omega

private theorem nextBit (n : ℕ) : (if n = 0 then [] else
    if n % 2 = 0 then false :: (n/2).bits else true :: (n/2).bits) = n.bits := by
  split
  · subst n; exact Nat.zero_bits.symm
  · split
    · have e : n = 2*(n/2) := by omega
      exact (Nat.bit0_bits _ (by omega)).symm.trans (congrArg Nat.bits e.symm)
    · have e : n = 2*(n/2)+1 := by omega
      exact (Nat.bit1_bits _).symm.trans (congrArg Nat.bits e.symm)

theorem Val.bits (a : Val E n) : Can E (fun i => (n i).bits) := by
  let k (i : E) := Nat.log 2 (n i) + 1
  have vk : Val E k := a.log.succ
  let f (i : E) (t : ℕ) := (n i / 2^(k i-t)).bits
  have v : Can E (fun i => f i (k i)) := by
    apply Can.iter f vk
    · apply (Can.zero E).congr
      intro i
      simp only [f, Nat.sub_zero, k, Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
        (n i)), Nat.zero_bits]
    · refine ⟨n, a.small, fun i t _ => ?_⟩
      unfold f
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr ((Nat.div_le_self _ _).trans_lt Nat.lt_two_pow_self)
    · intro D r t vt ht prev
      let q (i : D) := k (r i)-(t i+1)
      have qv : Val D q := (vk.pull r).sub vt.succ
      have small : Small D (fun i => 2^q i) := by
        apply (a.pull r).succ.small.mono
        intro i
        have le : q i ≤ Nat.log 2 (n (r i)) := by unfold q k; omega
        apply (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans
        by_cases hn : n (r i) = 0
        · simp [hn]
        · exact (Nat.pow_log_le_self 2 hn).trans (Nat.le_succ _)
      have divisor := (Val.const D 2).powVar qv (fun _ => by decide) small
      have u := (a.pull r).quot divisor (fun i => Nat.pow_pos (by decide))
      have w := u.rem (Val.const D 2) (fun _ => by decide)
      apply (u.zero.ite (Can.zero _) (w.zero.ite (prev.push false) (prev.push true))).congr
      intro i
      have e : k (r i)-t i = q i + 1 := by unfold q; specialize ht i; omega
      unfold f
      rw [e, pow_succ, ← Nat.div_div_eq_div_mul]
      exact nextBit _
  apply v.congr
  intro i
  simp [f]

theorem Series.bits {l : E → List ℕ} (h : Series E (fun _ => num) l) :
    Can E (fun i => expand (degreeInput (l i).get)) := by
  have z := h.map (fun _ => Nat.bits) (fun _ => id) (fun _ _ _ a => a.nat.bits)
  apply z.can.congr
  intro i
  rw [expand_input]
  simp only [tab, serial, List.map_id]
  rw [← List.ofFn_get (l i)]
  simp

end BDR.Machine
