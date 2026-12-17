import BDR.Many
import BDR.SweepDefs
import Mathlib.Data.Nat.Find

/-!
# Greedy grouping of contacts in blocks of consecutive rows

Count the complete groups that fit strictly before time `t`. When the count
is `g`, some interface has no contact at that count except possibly at
its last time. Otherwise one more group could already have been completed
before a time whose count is still `g`.
-/

namespace BDR.Layout

variable {E : Type} {r time : E → ℕ} {B H m t : ℕ}

/-- A sequence of `m` complete groups in rows `B` through `B + H + 1`,
using only contacts at times strictly less than `t`. -/
private def Packed (r time : E → ℕ) (B H m t : ℕ) : Prop :=
  ∃ e : Fin (H + 1) → Fin m → E,
    (∀ i j, r (e i j) = B + i.val) ∧
    (∀ i i' j j', j < j' → time (e i j) < time (e i' j')) ∧
    (∀ i j, time (e i j) < t)

private theorem packed_zero : Packed r time B H 0 t := by
  exact ⟨fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j,
    fun _ _ j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩

private theorem packed_mono {u : ℕ} (h : Packed r time B H m t) (htu : t ≤ u) :
    Packed r time B H m u := by
  obtain ⟨e, hr, horder, ht⟩ := h
  exact ⟨e, hr, horder, fun i j => Nat.lt_of_lt_of_le (ht i j) htu⟩

private theorem packed_append {u : ℕ} (h : Packed r time B H m t)
    (f : Fin (H + 1) → E) (hf : ∀ i, r (f i) = B + i.val)
    (hlo : ∀ i, t ≤ time (f i)) (hhi : ∀ i, time (f i) < u) :
    Packed r time B H (m + 1) u := by
  obtain ⟨e, hr, horder, ht⟩ := h
  let e' (i : Fin (H + 1)) (j : Fin (m + 1)) :=
    if hj : j.val < m then e i ⟨j.val, hj⟩ else f i
  refine ⟨e', ?_, ?_, ?_⟩
  · intro i j
    unfold e'
    split
    · exact hr _ _
    · exact hf _
  · intro i i' j j' hjj'
    have hj : j.val < m := by omega
    unfold e'
    rw [dif_pos hj]
    split
    · exact horder _ _ _ _ hjj'
    · exact Nat.lt_of_lt_of_le (ht _ _) (hlo _)
  · intro i j
    unfold e'
    split
    · exact Nat.lt_trans (ht _ _) (Nat.lt_of_le_of_lt (hlo i) (hhi i))
    · exact hhi _

/-- Choose a non-crossable interface at each group number. If none exists,
take an early contact from each interface. These fit between the earliest
of those contacts and a strictly later contact still in this group. -/
private theorem group_hole (g : ℕ → ℕ)
    (fits : ∀ t, Packed r time B H (g t) t)
    (full : ∀ t, ¬ Packed r time B H (g t + 1) t) (m : ℕ) :
    ∃ i : Fin (H + 1), ∀ e f,
      r e = B + i.val → g (time e) = m → g (time f) = m → time f ≤ time e := by
  classical
  by_contra h
  push Not at h
  choose e f hr he hf hlt using h
  obtain ⟨i, _, hfirst⟩ := Finset.exists_min_image Finset.univ
    (fun i => time (e i)) Finset.univ_nonempty
  obtain ⟨j, _, hlast⟩ := Finset.exists_max_image Finset.univ
    (fun i => time (e i)) Finset.univ_nonempty
  have before := fits (time (e i))
  rw [he i] at before
  have after := full (time (f j))
  rw [hf j] at after
  exact after (packed_append before e hr (fun a => hfirst a (Finset.mem_univ _))
    (fun a => Nat.lt_of_le_of_lt (hlast a (Finset.mem_univ _)) (hlt j)))

/-- The dichotomy also holds for repeated times and for an infinite contact
type. Only the finitely many interfaces of a single block are used. -/
theorem few_or_many (r time : E → ℕ) (H q : ℕ) :
    Few r time H q ∨ Many r time H q := by
  classical
  by_cases hmany : Many r time H q
  · exact Or.inr hmany
  left
  let base (b : ℕ) := b * (H + 2)
  have stop (b t : ℕ) : ¬ Packed r time (base b) H (3 * q + 2) t := by
    rintro ⟨e, hr, horder, _⟩
    exact hmany ⟨base b, e, hr, horder⟩
  have missing (b t : ℕ) : ∃ m, ¬ Packed r time (base b) H m t :=
    ⟨3 * q + 2, stop b t⟩
  -- The group number is one less than the first unattainable count.
  let g (b t : ℕ) := Nat.find (missing b t) - 1
  have hpos (b t : ℕ) : 0 < Nat.find (missing b t) :=
    (Nat.find_pos _).mpr (not_not.mpr packed_zero)
  have hlt (b t : ℕ) : g b t < Nat.find (missing b t) :=
    Nat.sub_lt (hpos b t) (by decide)
  have fits (b t : ℕ) : Packed r time (base b) H (g b t) t :=
    not_not.mp (Nat.find_min (missing b t) (hlt b t))
  have full (b t : ℕ) : ¬ Packed r time (base b) H (g b t + 1) t := by
    unfold g
    rw [Nat.sub_add_cancel (hpos b t)]
    exact Nat.find_spec (missing b t)
  choose i hi using fun b m => group_hole (g b) (fits b) (full b) m
  refine ⟨g, fun b m => base b + (i b m).val, ?_, ?_, ?_, ?_⟩
  · intro b t
    exact Nat.lt_of_lt_of_le (hlt b t) (Nat.find_min' (missing b t) (stop b t))
  · intro b t u htu
    exact Nat.sub_le_sub_right
      (Nat.find_mono (hp := missing b t) (hq := missing b u)
        (fun _ h h' => h (packed_mono h' htu))) 1
  · intro b m
    dsimp only [base]
    rw [Nat.succ_mul]
    have := (i b m).isLt
    omega
  · intro b e f hr hg
    exact hi b (g b (time e)) e f hr rfl hg.symm

end BDR.Layout
