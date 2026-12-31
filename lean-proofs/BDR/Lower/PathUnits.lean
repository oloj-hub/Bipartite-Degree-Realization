import BDR.Lower.PinBudget

/-! # Every row and column degree is a multiple of g -/
namespace BDR.Lower

theorem UnitBag.nil (g : ℤ) : UnitBag g 0 := by simp [UnitBag]

theorem UnitBag.pref_all {n : ℕ} {g : ℤ} {f : ℕ → Bag}
    (h : ∀ i < n, UnitBag g (f i)) : UnitBag g (pref n f) := by
  intro z hz
  obtain ⟨i,hi,e⟩ := mem_pref hz
  exact h _ hi _ e

namespace Plan
variable (p : Plan)

theorem row_unit {x : Bag} (h : UnitBag p.g x) (i : ℕ) (l r : ℤ) :
    UnitBag p.g (p.rowBlock i l r x) :=
  (((UnitBag.repeated _ (dvd_zero _)).add (p.frame.unitX p.units p.Eunit h)).add
    (UnitBag.repeated _ p.wUnit)).shifted (p.leftUnit _)

theorem col_unit {y : Bag} (h : UnitBag p.g y) (i : ℕ) :
    UnitBag p.g (p.colBlock i y) :=
  (p.frame.unitY p.units p.Eunit h).shifted (dvd_add (p.bottomUnit _) p.halfUnit)

theorem across_unit {y : ℤ} (h : p.g ∣ y) (i : ℕ) : UnitBag p.g (p.across i y) :=
  (UnitBag.repeated _ h).add (UnitBag.repeated _ (dvd_add h (dvd_refl _)))

theorem row_units : UnitBag p.g p.boards.p.row.all := by
  rw [row_pool]
  have d : p.g ∣ p.m := p.rightUnit _
  refine UnitBag.add (UnitBag.reflected (UnitBag.add (UnitBag.pref_all ?_) (UnitBag.pref_all ?_)) d)
    (UnitBag.reflected (UnitBag.add (UnitBag.pref_all ?_) (UnitBag.pref_all ?_)) d)
  · intro i hi
    exact p.row_unit (p.aReg (Nat.le_of_lt_succ hi)).xUnit _ _ _
  · intro i _
    simp only [pathA]
    split
    · exact UnitBag.repeated _ (p.probeUnit i)
    · exact UnitBag.nil _
  · intro i hi
    simp only [pathB,reference]
    split
    · rename_i e
      have t := (p.bReg (show i-1 < p.f by omega)).yUnit
      rw [Nat.sub_add_cancel e] at t
      exact p.row_unit t _ _ _
    · exact UnitBag.nil _
  · intro i _
    simp only [pathB]
    split
    · exact UnitBag.repeated _ (p.probeUnit i)
    · exact UnitBag.nil _

theorem col_units : UnitBag p.g p.boards.p.col.all := by
  rw [col_pool]
  refine UnitBag.add (UnitBag.pref_all ?_) (UnitBag.pref_all ?_)
  · intro i hi
    refine (p.col_unit (p.aReg (Nat.le_of_lt_succ hi)).yUnit i).add ?_
    unfold gapA
    split
    · exact p.across_unit (p.topUnit _) _
    · exact UnitBag.nil _
  · intro i hi
    simp only [pathB]
    apply UnitBag.add
    · split
      · rename_i h
        exact p.col_unit (p.bReg h).xUnit i
      · exact UnitBag.nil _
    · unfold gapB
      split
      · exact p.across_unit (dvd_sub (p.bottomUnit _) (dvd_refl _)) _
      · exact UnitBag.nil _

end Plan
end BDR.Lower
