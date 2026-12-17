import Mathlib.Logic.Relation
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic

/-!
# The comparison staircase

We work in the square of integer lattice points from 0 to n.  The two
one-step difference formulas express discrete concavity along each line.
The paths below are the reflexive transitive closures of elementary steps.
-/

namespace BDR

open Relation

variable {n : ℕ} {T : ℕ → ℕ → ℤ} {R S : ℕ → ℕ}

/-- One left or up step, with the comparison valid at both ends. -/
def admissibleStep (T : ℕ → ℕ → ℤ) (p q : ℕ × ℕ) : Prop :=
  0 ≤ T p.1 p.2 ∧ 0 ≤ T q.1 q.2 ∧
    ((p.1 = q.1 + 1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 + 1 = q.2))

section Line

variable {f : ℕ → ℤ} {a b c k : ℕ} {P : ℕ → ℕ}
  (hP : Antitone P) (hd : ∀ i < n, f (i + 1) - f i = (P (i + 1) : ℤ) - k)

include hP hd

private lemma line_rising (hab : a ≤ b) (hb : b ≤ n) (h : k ≤ P b) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have hi' := ih (by omega) (le_trans h (hP (Nat.le_succ i)))
    have := hd i (by omega)
    omega

private lemma line_falling (hab : a ≤ b) (hb : b ≤ n) (h : P (a + 1) ≤ k) : f b ≤ f a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have hi' := ih (by omega)
    have hs : P (i + 1) ≤ P (a + 1) := hP (Nat.succ_le_succ hi)
    have := hd i (by omega)
    omega

/-- The closed interval between two admissible points is admissible. -/
theorem staircase_segment (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ n)
    (ha₀ : 0 ≤ f a) (hc₀ : 0 ≤ f c) : 0 ≤ f b := by
  by_cases h : k ≤ P b
  · exact le_trans ha₀ (line_rising hP hd hab (le_trans hbc hc) h)
  · have : P (b + 1) ≤ P b := hP (Nat.le_succ b)
    exact le_trans hc₀ (line_falling hP hd hbc hc (by omega))

private lemma line_maximum (ha : a ≤ n) (hb : b ≤ n) (hk : P b = k) : f a ≤ f b := by
  rcases le_total a b with hab | hba
  · exact line_rising hP hd hab hb hk.ge
  · exact line_falling hP hd hba ha (le_trans (hP (Nat.le_succ b)) hk.le)

end Line

section Square

variable (hR : Antitone R) (hS : Antitone S)
  (hRn : ∀ i ≤ n, R i ≤ n)
  (hx : ∀ x y : ℕ, x < n → y ≤ n → T x y - T (x + 1) y = (y : ℤ) - R (x + 1))
  (hy : ∀ x y : ℕ, x ≤ n → y < n → T x (y + 1) - T x y = (S (y + 1) : ℤ) - x)
  (rows : ∀ y ≤ n, ∃ x ≤ n, 0 ≤ T x y)

include hR hS hRn hx hy rows

/-- When the next left step fails, we can climb at least to row R (x+1).
The comparison at the top of this interval is a row maximum. -/
theorem staircase_blocked_left {x y : ℕ} (hxn : x < n) (hyn : y ≤ n)
    (hp : 0 ≤ T (x + 1) y) (hbad : T x y < 0) :
    y < R (x + 1) ∧ ∀ z, y ≤ z → z ≤ R (x + 1) → 0 ≤ T (x + 1) z := by
  have hr := hRn (x + 1) hxn
  have hline : ∀ i < n, T (i+1) (R (x+1)) - T i (R (x+1)) =
      (R (i+1) : ℤ) - R (x+1) := by
    intro i hi
    have := hx i _ hi hr
    omega
  obtain ⟨a, ha, ha₀⟩ := rows _ hr
  have htop := le_trans ha₀ (line_maximum (f := fun i => T i (R (x+1))) hR hline
    ha (show x + 1 ≤ n from hxn) rfl)
  constructor
  · have := hx x y hxn hyn
    omega
  · intro z hz hzr
    exact staircase_segment hS (fun i hi => hy (x+1) i hxn hi) hz hzr hr hp htop

/-- At any admissible point other than the destination at least one
direction remains possible.  Row witnesses alone suffice. -/
theorem staircase_progress {x y : ℕ} (hxn : x ≤ n) (hyn : y ≤ n) (hp : 0 ≤ T x y)
    (hgoal : x ≠ 0 ∨ y ≠ n) :
    (0 < x ∧ 0 ≤ T (x - 1) y) ∨ (y < n ∧ 0 ≤ T x (y + 1)) := by
  cases x with
  | zero =>
    have hlt : y < n := by omega
    have := hy 0 y hxn hlt
    exact Or.inr ⟨hlt, by omega⟩
  | succ x =>
    by_cases h : 0 ≤ T x y
    · exact Or.inl ⟨Nat.succ_pos x, h⟩
    · obtain ⟨hlt, hseg⟩ := staircase_blocked_left hR hS hRn hx hy rows hxn hyn hp (by omega)
      exact Or.inr ⟨lt_of_lt_of_le hlt (hRn _ hxn), hseg _ (Nat.le_succ y) hlt⟩

end Square

/-- The dual turn property.  When up is blocked, the whole horizontal
segment to the column S (y+1) is admissible. -/
theorem staircase_blocked_up (hR : Antitone R) (hS : Antitone S)
    (hx : ∀ x y : ℕ, x < n → y ≤ n → T x y - T (x + 1) y = (y : ℤ) - R (x + 1))
    (hy : ∀ x y : ℕ, x ≤ n → y < n → T x (y + 1) - T x y = (S (y + 1) : ℤ) - x)
    (cols : ∀ x ≤ n, ∃ y ≤ n, 0 ≤ T x y)
    {x y : ℕ} (hxn : x ≤ n) (hyn : y < n) (hp : 0 ≤ T x y) (hbad : T x (y+1) < 0) :
    S (y+1) < x ∧ ∀ z, S (y+1) ≤ z → z ≤ x → 0 ≤ T z y := by
  have hlt : S (y+1) < x := by
    have := hy x y hxn hyn
    omega
  have hs : S (y+1) ≤ n := le_trans hlt.le hxn
  obtain ⟨a, ha, ha₀⟩ := cols _ hs
  have hpeak : 0 ≤ T (S (y+1)) (y+1) :=
    le_trans ha₀ (line_maximum hS (fun i hi => hy _ i hs hi) ha (show y+1 ≤ n from hyn) rfl)
  have hleft : 0 ≤ T (S (y+1)) y := by
    have := hy _ y hs hyn
    omega
  have hd : ∀ i < n, T (i+1) y - T i y = (R (i+1) : ℤ) - y := by
    intro i hi
    have := hx i y hi hyn.le
    omega
  exact ⟨hlt, fun _ h₁ h₂ => staircase_segment (f := fun i => T i y) hR hd h₁ h₂ hxn hleft hp⟩

/-- The Boolean records the current direction, true for left and false
for up.  A direction can change only when continuing it is impossible. -/
def greedyStep (n : ℕ) (T : ℕ → ℕ → ℤ) (p q : (ℕ × ℕ) × Bool) : Prop :=
  admissibleStep T p.1 q.1 ∧
  (q.2 = true ↔ p.1.1 = q.1.1 + 1) ∧
  (p.2 = true → 0 < p.1.1 → 0 ≤ T (p.1.1 - 1) p.1.2 → q.2 = true) ∧
  (p.2 = false → p.1.2 < n → 0 ≤ T p.1.1 (p.1.2 + 1) → q.2 = false)

private lemma greedy_walk
    (next : ∀ x y : ℕ, x ≤ n → y ≤ n → 0 ≤ T x y → (x ≠ 0 ∨ y ≠ n) →
      (0 < x ∧ 0 ≤ T (x - 1) y) ∨ (y < n ∧ 0 ≤ T x (y + 1)))
    (x y : ℕ) (d : Bool) (hxn : x ≤ n) (hyn : y ≤ n) (hp : 0 ≤ T x y) :
    ∃ e, ReflTransGen (greedyStep n T) ((x,y),d) ((0,n),e) := by
  by_cases hgoal : x = 0 ∧ y = n
  · obtain ⟨rfl, rfl⟩ := hgoal
    exact ⟨d, .refl⟩
  have hstep := next x y hxn hyn hp (by omega)
  by_cases h : (0 < x ∧ 0 ≤ T (x - 1) y) ∧ (d = true ∨ ¬ (y < n ∧ 0 ≤ T x (y + 1)))
  · obtain ⟨⟨hx, hleft⟩, hd⟩ := h
    obtain ⟨e, he⟩ := greedy_walk next (x - 1) y true (by omega) hyn hleft
    refine ⟨e, he.head ?_⟩
    refine ⟨⟨hp, hleft, Or.inl ⟨?_, rfl⟩⟩, ?_, fun _ _ _ => rfl, ?_⟩
    · exact (Nat.sub_add_cancel hx).symm
    · exact iff_of_true rfl (Nat.sub_add_cancel hx).symm
    · intro hd' hy hu
      exact hd.resolve_right (fun hno => hno ⟨hy, hu⟩) |>.symm.trans hd'
  · have hu : y < n ∧ 0 ≤ T x (y + 1) :=
      hstep.elim (fun hl => Classical.byContradiction fun hno => h ⟨hl, Or.inr hno⟩) id
    obtain ⟨e, he⟩ := greedy_walk next x (y + 1) false hxn hu.1 hu.2
    refine ⟨e, he.head ?_⟩
    refine ⟨⟨hp, hu.2, Or.inr ⟨rfl, rfl⟩⟩, ?_, ?_, fun _ _ _ => rfl⟩
    · exact iff_of_false Bool.false_ne_true (Nat.ne_of_lt (Nat.lt_succ_self x))
    · intro hd hx hl
      exact (h ⟨⟨hx, hl⟩, Or.inl hd⟩).elim
termination_by x + (n - y)
decreasing_by all_goals omega

section Path

variable (hR : Antitone R) (hS : Antitone S)
  (hRn : ∀ i ≤ n, R i ≤ n)
  (hx : ∀ x y : ℕ, x < n → y ≤ n → T x y - T (x + 1) y = (y : ℤ) - R (x + 1))
  (hy : ∀ x y : ℕ, x ≤ n → y < n → T x (y + 1) - T x y = (S (y + 1) : ℤ) - x)
  (rows : ∀ y ≤ n, ∃ x ≤ n, 0 ≤ T x y)
  (start : 0 ≤ T n 0)

include hR hS hRn hx hy rows start

/-- Start by preferring left steps.  Continue in each direction until
blocked, then turn.  This walk reaches the opposite corner. -/
theorem greedy_staircase_with_direction :
    ∃ e, ReflTransGen (greedyStep n T) ((n,0),true) ((0,n),e) :=
  greedy_walk (fun _ _ => staircase_progress hR hS hRn hx hy rows)
    n 0 true le_rfl (Nat.zero_le n) start

/-- The greedy construction gives an elementary admissible comparison path. -/
theorem greedy_staircase : ReflTransGen (admissibleStep T) (n,0) (0,n) := by
  obtain ⟨_, h⟩ := greedy_staircase_with_direction hR hS hRn hx hy rows start
  exact h.lift Prod.fst (fun _ _ hs => hs.1)

end Path

private lemma staircase_coverage {p : ℕ × ℕ} (start : 0 ≤ T n 0)
    (h : ReflTransGen (admissibleStep T) (n,0) p) :
    p.1 ≤ n ∧ (∀ y ≤ p.2, ∃ x ≤ n, 0 ≤ T x y) ∧
    (∀ x, p.1 ≤ x → x ≤ n → ∃ y ≤ p.2, 0 ≤ T x y) := by
  induction h with
  | refl =>
    refine ⟨le_rfl, ?_, ?_⟩
    · intro y hy
      obtain rfl := Nat.eq_zero_of_le_zero hy
      exact ⟨n, le_rfl, start⟩
    · intro x hx hxn
      obtain rfl := le_antisymm hxn hx
      exact ⟨0, le_rfl, start⟩
  | @tail p q _ hs ih =>
    obtain ⟨hx, hrows, hcols⟩ := ih
    obtain ⟨_, hq, hstep⟩ := hs
    have hqx : q.1 ≤ n := by omega
    refine ⟨hqx, ?_, ?_⟩
    · intro y hy
      by_cases ht : y ≤ p.2
      · exact hrows _ ht
      · have heq : y = q.2 := by omega
        exact ⟨q.1, hqx, heq.symm ▸ hq⟩
    · intro x hqx' hxn
      by_cases ht : p.1 ≤ x
      · obtain ⟨y, hy, hxy⟩ := hcols x ht hxn
        exact ⟨y, by omega, hxy⟩
      · have heq : x = q.1 := by omega
        exact ⟨q.2, le_rfl, heq.symm ▸ hq⟩

/-- Along an elementary path no row or column can be skipped.  The separate
start hypothesis handles n = 0, for which the path can have no edges. -/
theorem staircase_rows_columns (start : 0 ≤ T n 0)
    (h : ReflTransGen (admissibleStep T) (n,0) (0,n)) :
    (∀ y ≤ n, ∃ x ≤ n, 0 ≤ T x y) ∧ (∀ x ≤ n, ∃ y ≤ n, 0 ≤ T x y) := by
  obtain ⟨_, hr, hc⟩ := staircase_coverage start h
  exact ⟨hr, fun x => hc x (Nat.zero_le x)⟩

theorem staircase_iff_rows (hR : Antitone R) (hS : Antitone S)
    (hRn : ∀ i ≤ n, R i ≤ n)
    (hx : ∀ x y : ℕ, x < n → y ≤ n → T x y - T (x + 1) y = (y : ℤ) - R (x + 1))
    (hy : ∀ x y : ℕ, x ≤ n → y < n → T x (y + 1) - T x y = (S (y + 1) : ℤ) - x)
    (start : 0 ≤ T n 0) :
    ReflTransGen (admissibleStep T) (n,0) (0,n) ↔ ∀ y ≤ n, ∃ x ≤ n, 0 ≤ T x y :=
  ⟨fun h => (staircase_rows_columns start h).1, fun h => greedy_staircase hR hS hRn hx hy h start⟩

/-- A straight segment in the square.  Only the comparisons at its endpoints
are required, as when the path is recorded by its turns. -/
def comparisonSegment (n : ℕ) (T : ℕ → ℕ → ℤ) (p q : ℕ × ℕ) : Prop :=
  p.1 ≤ n ∧ q.2 ≤ n ∧ 0 ≤ T p.1 p.2 ∧ 0 ≤ T q.1 q.2 ∧
    ((q.1 ≤ p.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≤ q.2))

private lemma horizontal_steps {a b y : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i ≤ b → 0 ≤ T i y) :
    ReflTransGen (admissibleStep T) (b,y) (a,y) := by
  induction b, hab using Nat.le_induction with
  | base => exact .refl
  | succ i hi ih =>
    have he := ih (fun j hj hji => h j hj (Nat.le_succ_of_le hji))
    have hs : admissibleStep T (i+1,y) (i,y) :=
      ⟨h _ (Nat.le_succ_of_le hi) le_rfl, h i hi (Nat.le_succ i), Or.inl ⟨rfl,rfl⟩⟩
    exact he.head hs

private lemma vertical_steps {a b x : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i ≤ b → 0 ≤ T x i) :
    ReflTransGen (admissibleStep T) (x,a) (x,b) := by
  induction b, hab using Nat.le_induction with
  | base => exact .refl
  | succ i hi ih =>
    have he := ih (fun j hj hji => h j hj (Nat.le_succ_of_le hji))
    exact he.tail ⟨h i hi (Nat.le_succ i), h _ (Nat.le_succ_of_le hi) le_rfl, Or.inr ⟨rfl,rfl⟩⟩

/-- Each segment with admissible endpoints expands to admissible unit steps. -/
theorem comparisonSegment.steps (hR : Antitone R) (hS : Antitone S)
    (hx : ∀ x y : ℕ, x < n → y ≤ n → T x y - T (x + 1) y = (y : ℤ) - R (x + 1))
    (hy : ∀ x y : ℕ, x ≤ n → y < n → T x (y + 1) - T x y = (S (y + 1) : ℤ) - x)
    {p q : ℕ × ℕ} (h : comparisonSegment n T p q) :
    ReflTransGen (admissibleStep T) p q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  simp only [comparisonSegment] at h
  rcases h with ⟨hxn, hvn, hp, hq, ⟨hu, rfl⟩ | ⟨rfl, hyv⟩⟩
  · apply horizontal_steps hu
    have hd : ∀ i < n, T (i+1) y - T i y = (R (i+1) : ℤ) - y := by
      intro i hi
      have := hx i y hi hvn
      omega
    exact fun _ h₁ h₂ => staircase_segment (f := fun i => T i y) hR hd h₁ h₂ hxn hq hp
  · apply vertical_steps hyv
    exact fun _ h₁ h₂ => staircase_segment hS (fun i hi => hy x i hxn hi) h₁ h₂ hvn hp hq

private lemma steps_to_segments {p : ℕ × ℕ}
    (h : ReflTransGen (admissibleStep T) (n,0) p) (hpn : p.2 ≤ n) :
    p.1 ≤ n ∧ ReflTransGen (comparisonSegment n T) (n,0) p := by
  induction h with
  | refl => exact ⟨le_rfl, .refl⟩
  | @tail p q _ hs ih =>
    obtain ⟨hp, hq, hstep⟩ := hs
    obtain ⟨hpx, he⟩ := ih (by omega)
    exact ⟨by omega, he.tail ⟨hpx, hpn, hp, hq, by omega⟩⟩

/-- The comparison test can be made at the endpoints and turns of a
staircase.  This is the row-inequality formulation of the path criterion. -/
theorem staircase_turns_iff_rows (hR : Antitone R) (hS : Antitone S)
    (hRn : ∀ i ≤ n, R i ≤ n)
    (hx : ∀ x y : ℕ, x < n → y ≤ n → T x y - T (x + 1) y = (y : ℤ) - R (x + 1))
    (hy : ∀ x y : ℕ, x ≤ n → y < n → T x (y + 1) - T x y = (S (y + 1) : ℤ) - x)
    (start : 0 ≤ T n 0) :
    ReflTransGen (comparisonSegment n T) (n,0) (0,n) ↔ ∀ y ≤ n, ∃ x ≤ n, 0 ≤ T x y := by
  rw [← staircase_iff_rows hR hS hRn hx hy start]
  exact ⟨fun h => h.lift' id (fun _ _ hs => hs.steps hR hS hx hy),
    fun h => (steps_to_segments h le_rfl).2⟩

end BDR
