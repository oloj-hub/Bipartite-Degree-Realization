import BDR.MarkedGrid
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Find

/-!
# Column intervals and good levels

To skip bad levels, take the first level by which every path to the
given layer has visited enough good levels. Appending a single step
shows both that this level is good and that all three predecessors
have already reached the preceding time.
-/

namespace BDR.Sharp
open Finset

/-- Time t uses the level chosen on layer i. Only times 0 through N
and layers 0 through H-1 matter. -/
structure GoodLevels (H N k : ℕ) (Bad : ℕ → ℕ → Prop) where
  level : ℕ → ℕ → ℕ
  zero : ∀ i, i < H → level i 0 = 0
  bound : ∀ i, i < H → ∀ t, t ≤ N → level i t ≤ t+k
  good : ∀ i, i < H → ∀ t, t < N → ¬ Bad i (level i (t+1))
  step : ∀ i, i < H → ∀ j, j < H → i ≤ j+1 → j ≤ i+1 →
    ∀ t, t < N → level j t < level i (t+1)

section Skip

variable (Bad : ℕ → ℕ → Prop) [DecidableRel Bad] {H L N k i j s t : ℕ}

private def ready (H i t s : ℕ) : Prop :=
  ∀ path : ℕ → ℕ, (∀ a, path a < H) →
    (∀ a, path a ≤ path (a+1)+1 ∧ path (a+1) ≤ path a+1) → path s = i →
      t + ((Icc 1 s).filter (fun a => Bad (path a) a)).card ≤ s

private theorem ready_prev (hi : i < H) (hij : i ≤ j+1) (hji : j ≤ i+1)
    (h : ready Bad H i (t+1) (s+1)) :
    ready Bad H j (if Bad i (s+1) then t+1 else t) s := by
  intro p ph pm pe
  let q (a : ℕ) := if a ≤ s then p a else i
  have qh (a) : q a < H := by unfold q; split; exact ph _; exact hi
  have qm (a) : q a ≤ q (a+1)+1 ∧ q (a+1) ≤ q a+1 := by
    rcases lt_trichotomy a s with ha | rfl | ha
    · simpa only [q, if_pos ha.le, if_pos (show a+1 ≤ s from ha)] using pm a
    · simp [q, pe, hij, hji]
    · have hs : ¬a+1 ≤ s := by omega
      simp [q, not_le.mpr ha, hs]
  have qe : q (s+1) = i := by simp [q]
  have e : (Icc 1 (s+1)) = insert (s+1) (Icc 1 s) := by
    ext a
    simp only [mem_Icc, mem_insert]
    omega
  have ea : (Icc 1 s).filter (fun a => Bad (q a) a) =
      (Icc 1 s).filter (fun a => Bad (p a) a) := by
    apply filter_congr
    intro a ha
    rw [show q a = p a from if_pos (mem_Icc.mp ha).2]
  have dis : s+1 ∉ (Icc 1 s).filter (fun a => Bad (p a) a) := by simp
  have count := h q qh qm qe
  rw [e, filter_insert, qe, ea] at count
  by_cases bad : Bad i (s+1)
  · rw [if_pos bad, card_insert_of_notMem dis] at count
    rw [if_pos bad]
    omega
  · rw [if_neg bad] at count
    rw [if_neg bad]
    omega

/-- The same path bound suffices simultaneously for all layers and times. -/
theorem skip_bad_levels (room : N+k ≤ L)
    (few : ∀ path : ℕ → ℕ, (∀ s, path s < H) →
      (∀ s, path s ≤ path (s+1)+1 ∧ path (s+1) ≤ path s+1) →
      ((Icc 1 L).filter (fun s => Bad (path s) s)).card ≤ k) :
    Nonempty (GoodLevels H N k Bad) := by
  classical
  have start (i t : ℕ) (ht : t ≤ N) : ready Bad H i t (t+k) := by
    intro p hp pm _
    have le := card_le_card (filter_subset_filter (fun a => Bad (p a) a)
      (Icc_subset_Icc (le_refl 1) (show t+k ≤ L by omega)))
    exact Nat.add_le_add_left (le.trans (few p hp pm)) _
  have chooseLevel (i t : ℕ) : ∃ s, t ≤ N →
      ready Bad H i t s ∧ ∀ r, ready Bad H i t r → s ≤ r := by
    by_cases ht : t ≤ N
    · have h : ∃ s, ready Bad H i t s := ⟨_, start i t ht⟩
      exact ⟨Nat.find h, fun _ => ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose level spec using chooseLevel
  have pos (i) (hi : i < H) (t) (ht : t < N) : 0 < level i (t+1) := by
    have := (spec i (t+1) ht).1 (fun _ => i) (fun _ => hi)
      (fun _ => ⟨Nat.le_succ _, Nat.le_succ _⟩) rfl
    omega
  have good (i) (hi : i < H) (t) (ht : t < N) : ¬ Bad i (level i (t+1)) := by
    intro bad
    obtain ⟨h,least⟩ := spec i (t+1) ht
    obtain ⟨s,eq⟩ := Nat.exists_eq_succ_of_ne_zero (pos i hi t ht).ne'
    rw [eq] at h bad
    have prev := ready_prev Bad hi (Nat.le_succ _) (Nat.le_succ _) h
    rw [if_pos bad] at prev
    have := least _ prev
    omega
  refine ⟨level, ?_, ?_, good, ?_⟩
  · intro i _
    apply Nat.eq_zero_of_le_zero
    apply (spec i 0 (by omega)).2
    intro p _ _ _
    simp
  · exact fun i _ t ht => (spec i t ht).2 _ (start i t ht)
  · intro i hi j _ hij hji t ht
    obtain ⟨s,eq⟩ := Nat.exists_eq_succ_of_ne_zero (pos i hi t ht).ne'
    have h := (spec i (t+1) ht).1
    have hb := good i hi t ht
    rw [eq] at h hb
    have prev := ready_prev Bad hi hij hji h
    rw [if_neg hb] at prev
    have := (spec j t ht.le).2 _ prev
    omega

end Skip

/-- A closed interval of column indices. -/
structure ColInterval where
  left : ℕ
  right : ℕ
  deriving DecidableEq

def ColInterval.gaps (I : ColInterval) : ℕ := I.right - I.left

/-- B²(8A₀)^t for B = 2^T and A₀ = 2^200. -/
def levelGaps (T t : ℕ) := 2 ^ (2*T + 203*t)

theorem levelGaps_step (T t : ℕ) :
    levelGaps T (t+1) = 8 * 2^200 * levelGaps T t := by
  unfold levelGaps
  rw [show 2*T + 203*(t+1) = 203 + (2*T+203*t) by omega, Nat.pow_add]
  rfl

theorem levelGaps_top (T : ℕ) : levelGaps T (12*T) = 2^(2438*T) := by
  unfold levelGaps
  congr 1
  omega

theorem levelGaps_lower {T : ℕ} (ht : 4 ≤ T) (t) : 256 ≤ levelGaps T t := by
  exact Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (show 8 ≤ 2*T+203*t by omega)

def ColInterval.mid (I : ColInterval) : ColInterval :=
  ⟨I.left + I.gaps/4 - 10, I.right - I.gaps/4 + 10⟩

/-- Children begin twenty-one columns after the preceding endpoint,
so exactly twenty unused indices separate consecutive intervals. -/
def ColInterval.child (I : ColInterval) (j : ℕ) : ColInterval :=
  let w := I.gaps / (8 * 2^200)
  let l := I.left + I.gaps/4 + 21 + j*(w+21)
  ⟨l, l + w⟩

namespace ColInterval

variable {I : ColInterval} {T t a b j : ℕ}

theorem child_gaps (h : I.gaps = levelGaps T (t+1)) (j : ℕ) :
    (I.child j).gaps = levelGaps T t := by
  simp only [child, gaps, Nat.add_sub_cancel_left]
  change I.gaps / (8 * 2^200) = _
  rw [h, levelGaps_step, Nat.mul_div_cancel_left _ (by decide)]

theorem child_sep (I : ColInterval) (hab : a < b) :
    (I.child a).right + 20 < (I.child b).left := by
  let w := I.gaps / (8 * 2^200)
  have le := Nat.mul_le_mul_right (w+21) (show a+1 ≤ b from hab)
  rw [Nat.succ_mul] at le
  simp only [child]
  dsimp only [w] at le
  omega

theorem child_middle (ht : 4 ≤ T) (h : I.gaps = levelGaps T (t+1)) (hj : j < 2^200) :
    I.left + I.gaps/4 + 20 < (I.child j).left ∧
    (I.child j).right + 20 < I.right - I.gaps/4 := by
  have hw : I.gaps / (8 * 2^200) = levelGaps T t := by
    rw [h, levelGaps_step, Nat.mul_div_cancel_left _ (by decide)]
  have size := levelGaps_lower ht t
  have span := h.trans (levelGaps_step T t)
  have sub := Nat.mul_le_mul_right (levelGaps T t + 21) (show j+1 ≤ 2^200 from hj)
  rw [Nat.succ_mul, Nat.mul_add (2^200)] at sub
  have whole : I.gaps = I.right - I.left := rfl
  simp only [child, hw]
  omega

theorem child_enlarged (ht : 4 ≤ T) (h : I.gaps = levelGaps T (t+1)) (hj : j < 2^200) :
    I.mid.left ≤ (I.child j).left - 1 ∧ (I.child j).right + 1 ≤ I.mid.right := by
  have := child_middle ht h hj
  simp only [mid]
  omega

theorem mid_inside (h : 256 ≤ I.gaps) :
    I.left + I.gaps/8 ≤ I.mid.left ∧ I.mid.right + I.gaps/8 ≤ I.right := by
  have whole : I.gaps = I.right - I.left := rfl
  simp only [mid]
  omega

end ColInterval

/-- Flatten superblock, panel and within-panel interval in this order. -/
def intervalIndex (T a b c : ℕ) := (a * 2^(5*T) + b) * 2^(8*T) + c

def initialInterval (T a b c : ℕ) : ColInterval :=
  let w := levelGaps T (12*T)
  let l := 10 + intervalIndex T a b c * (w+11)
  ⟨l,l+w⟩

theorem initialInterval_gaps (T a b c : ℕ) :
    (initialInterval T a b c).gaps = levelGaps T (12*T) := by
  simp [ColInterval.gaps, initialInterval]

private theorem pack_columns {T : ℕ} (ht : 1 ≤ T) :
    2^(23*T) * (levelGaps T (12*T) + 11) + 10 < 2^(3000*T) := by
  have h₁ : 1 ≤ 2^(23*T) := Nat.one_le_two_pow
  have h₂ : 21 ≤ 2^(2438*T) := by
    apply le_trans (b := 2^5) (by decide)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have sp := Nat.mul_le_mul_left (2^(23*T)) h₂
  have he : 2^(23*T) * 2^(2438*T) = 2^(2461*T) := by
    rw [← Nat.pow_add, show 23*T+2438*T = 2461*T by omega]
  rw [levelGaps_top, Nat.mul_add, he]
  rw [he] at sp
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2461*T+2 ≤ 3000*T by omega))
  rw [Nat.pow_add]
  omega

private theorem pack_index {a b c d s : ℕ} (ha : a < b) (hc : c < s) :
    a*s + c < b*s + d := by
  have := Nat.mul_le_mul_right s (show a+1 ≤ b from ha)
  rw [Nat.succ_mul] at this
  omega

theorem initialInterval_bounds {T a b c : ℕ} (ht : 1 ≤ T)
    (ha : a < 2^(10*T)) (hb : b < 2^(5*T)) (hc : c < 2^(8*T)) :
    10 ≤ (initialInterval T a b c).left ∧ (initialInterval T a b c).right + 10 < 2^(3000*T) := by
  have index : intervalIndex T a b c < 2^(23*T) := by
    have h := pack_index (pack_index ha hb (d := 0)) hc (d := 0)
    rw [Nat.add_zero, Nat.add_zero, ← Nat.pow_add, ← Nat.pow_add,
      show 10*T + 5*T + 8*T = 23*T by omega] at h
    exact h
  have room := Nat.mul_le_mul_right (levelGaps T (12*T)+11)
    (show intervalIndex T a b c + 1 ≤ 2^(23*T) from index)
  rw [Nat.succ_mul] at room
  have := pack_columns ht
  simp only [initialInterval]
  omega

theorem initialInterval_sep {T a b c a' b' c' : ℕ}
    (hb : b < 2^(5*T)) (hc : c < 2^(8*T))
    (h : a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c < c')) :
    (initialInterval T a b c).right + 10 < (initialInterval T a' b' c').left := by
  have idx : intervalIndex T a b c < intervalIndex T a' b' c' := by
    rcases h with h|⟨rfl,h|⟨rfl,h⟩⟩
    · exact pack_index (pack_index h hb) hc
    · exact pack_index (Nat.add_lt_add_left h _) hc
    · exact Nat.add_lt_add_left h _
  have room := Nat.mul_le_mul_right (levelGaps T (12*T)+11)
    (show intervalIndex T a b c + 1 ≤ intervalIndex T a' b' c' from idx)
  rw [Nat.succ_mul] at room
  simp only [initialInterval]
  omega

end BDR.Sharp
