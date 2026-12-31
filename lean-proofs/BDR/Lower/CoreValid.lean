import BDR.Lower.Core

/-! # The reference filling is a balanced chain -/
namespace BDR.Lower
open Multiset

namespace UnitBag
variable {g a : ℤ} {x y : Bag}

theorem sub (h : UnitBag g x) (e : y ≤ x) : UnitBag g y :=
  fun _ hx => h _ (subset_of_le e hx)

theorem add (h : UnitBag g x) (e : UnitBag g y) : UnitBag g (x+y) :=
  fun _ hx => (mem_add.mp hx).elim (h _) (e _)

theorem shifted (h : UnitBag g x) (e : g ∣ a) : UnitBag g (shift a x) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
  exact dvd_add e (h _ hw)

theorem single (e : g ∣ a) : UnitBag g {a} := fun _ hz => (mem_singleton.mp hz).symm ▸ e

theorem repeated (m : ℤ) (e : g ∣ a) : UnitBag g (copies m a) := by
  intro z hz
  rwa [eq_of_mem_replicate hz]

theorem weaken {l : ℤ} (h : UnitBag g x) (e : l ∣ g) : UnitBag l x :=
  fun _ hx => e.trans (h _ hx)

theorem sum (h : UnitBag g x) : g ∣ x.sum := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [sum_cons]
    exact dvd_add (h _ (mem_cons_self _ _)) (ih (fun _ hx => h _ (mem_cons_of_mem hx)))

end UnitBag

namespace Tree
variable (T : Tree)

theorem deck_unit (s t : ℕ) (f : Fill) {l : ℤ} (u : l ∣ T.H)
    (h : ∀ r j, UnitBag l (f r j)) : UnitBag l (T.deck s t f) := by
  induction s generalizing t with
  | zero => rw [deck_zero]; exact h _ _
  | succ s ih =>
    rw [deck_step]
    exact ((ih _).add ((h _ _).shifted (u.trans (T.width_unit _)))).add
      ((ih _).shifted (u.trans (T.after_unit _)))

theorem stock_unit (i : ℕ) (σ : ℤ) : UnitBag T.w.g (full (T.stock i σ)) := by
  rw [T.reference,filled]
  apply T.deck_unit _ _ _ T.Hunit
  intro r t
  have q (j) : T.H ∣ T.atScale i (σ*eps i) r j :=
    dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have p : T.H ∣ T.pinAt i (σ*eps i) r :=
    dvd_add (q _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have c : T.w.g ∣ T.debit i σ r t := by
    unfold debit
    split_ifs <;> first | exact dvd_zero _ | apply dvd_sub _ (T.tag_unit _ _)
    · exact adjust_unit _ _ _
    · exact dvd_zero _
  have d : T.w.g ∣ T.send T.w.len i σ r t := by
    unfold send
    split
    · exact dvd_add (T.tag_unit _ _) (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    · exact dvd_zero _
  exact ((UnitBag.single (dvd_add (T.Hunit.trans p) c)).add
    ((T.marker_unit _ _ _).weaken T.Hunit)).add
    (UnitBag.single (dvd_add (T.Hunit.trans (dvd_mul_right _ _)) d))

theorem refSigned : SignedSteps T.w T.w.len := fun _ _ _ _ => .inl rfl
theorem refLimited : Limited T.w T.w.len T.w.B := T.refSigned.limited T.ok
theorem range : 0+2^T.d ≤ T.w.p := by rw [Nat.zero_add,← T.depth]

theorem built {s : Grid} (h : Limited T.w s T.w.B) {i : ℕ} (hi : i < T.w.last) :
    Prepared (T.filled s i 1) (T.filled s (i+1) (-1)) T.L
      (expected T.w s i 0) (expected T.w s (i+2) 0) := by
  simpa only [L,filled,Nat.zero_add,← T.depth,expected_end T.ok] using (T.ready h hi).entire T.range

theorem builtCut {s : Grid} (h : Limited T.w s T.w.B) {i k : ℕ}
    (hi : i < T.w.last) (hk : k ≤ T.w.p) :
    Prepared (T.deck T.d 0 (through k (T.place s i 1)))
      (T.deck T.d 0 (through k (T.place s (i+1) (-1))))
      (T.reach T.d k) (expected T.w s i 0) (expected T.w s i k) := by
  simpa only [Nat.sub_zero] using (T.ready h hi).cut T.range (Nat.zero_le k)
    (by rw [Nat.zero_add,← T.depth]; exact hk)

theorem large_L : T.w.g ≤ T.L := T.edit_big.trans
  (le_trans (by have := T.edit_pos; have := T.edit_small; omega : T.edit ≤ T.H) (T.width_big _))

theorem chain : Chain T.w.f T.w.g T.L T.P T.jobs := by
  obtain ⟨a,b,c⟩ := expected_out (T.refSigned.quiet T.ok)
  have g := T.w.unit
  have l := T.large_L
  refine ⟨T.ok.lines,by omega,by omega,l,T.Hunit.trans (T.width_unit _),by unfold P; omega,
    ?_,fun i => expected T.w T.w.len i 0,a,b,c,?_⟩
  · intro i hi
    refine ⟨?_,T.stock_unit _ _,T.stock_unit _ _,T.pins_le _ _,T.pins_le _ _⟩
    simp only [jobs,T.reference]
    exact (T.built T.refLimited (Nat.lt_succ_of_le hi)).tile
  · intro i hi
    simp only [jobs,T.reference]
    exact (T.built T.refLimited (Nat.lt_succ_of_le hi)).val

end Tree
end BDR.Lower
