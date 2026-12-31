import BDR.Lower.Compute

/-!
# Prefix sums on alternate lines

Previous edges in a matrix have the same parity. Keeping a separate
prefix for each line makes a cut on edge i the difference between two
quantities at i and i+1. The same identity will be used for counting
misplaced copies and later for reading their signs.
-/
namespace BDR.Lower

def eps (i : ℕ) : ℤ := if i%2 = 0 then 1 else -1

@[simp] theorem eps_even (i : ℕ) : eps (2*i) = 1 := by simp [eps]
@[simp] theorem eps_next (i : ℕ) : eps (i+1) = -eps i := by
  unfold eps
  split <;> split <;> omega
@[simp] theorem eps_twice (i : ℕ) : eps i * eps i = 1 := by unfold eps; split <;> decide
@[simp] theorem eps_abs (i : ℕ) : |eps i| = 1 := by unfold eps; split <;> decide

/-- Sum over earlier lines on the same axis. -/
def past (f : ℕ → ℤ) (i : ℕ) := pref (i/2) (fun j => f (2*j+i%2))

@[simp] theorem past_zero (f : ℕ → ℤ) : past f 0 = 0 := pref_zero _
@[simp] theorem past_one (f : ℕ → ℤ) : past f 1 = 0 := pref_zero _
@[simp] theorem past_two (f : ℕ → ℤ) (i : ℕ) : past f (i+2) = past f i + f i := by
  unfold past
  rw [show (i+2)/2 = i/2+1 by omega,show (i+2)%2 = i%2 by omega,pref_step,
    show 2*(i/2)+i%2 = i by omega]

theorem past_eq {f g : ℕ → ℤ} {i : ℕ} (h : ∀ j < i, f j = g j) : past f i = past g i :=
  pref_eq (fun j hj => h _ (by omega))

theorem past_sum (i n : ℕ) (f : ℕ → ℕ → ℤ) :
    past (fun j => pref n (fun k => f k j)) i = pref n (fun k => past (f k) i) :=
  pref_comm _ _ _

theorem past_add (i : ℕ) (f g : ℕ → ℤ) :
    past (fun j => f j+g j) i = past f i + past g i := pref_plus _ _ _

theorem past_sub (i : ℕ) (f g : ℕ → ℤ) :
    past (fun j => f j-g j) i = past f i - past g i := pref_sub _ _ _

theorem past_mul (i : ℕ) (b : ℤ) (f : ℕ → ℤ) :
    past (fun j => b*f j) i = b * past f i := pref_mul _ _ _

theorem past_abs {i : ℕ} {f : ℕ → ℤ} {b : ℤ} (h : ∀ j < i, |f j| ≤ b) :
    |past f i| ≤ (↑(i/2) : ℤ)*b := pref_abs (fun j hj => h _ (by omega))

theorem past_dvd {i : ℕ} {f : ℕ → ℤ} {b : ℤ} (h : ∀ j < i, b ∣ f j) :
    b ∣ past f i := pref_dvd (fun j hj => h _ (by omega))

theorem past_balance (i : ℕ) (f : ℕ → ℤ) :
    past f i + past f (i+1) = pref i f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pref_step,show i.succ+1 = i+2 by rfl,past_two,← ih]
    ring

theorem past_alt (i : ℕ) (f : ℕ → ℤ) :
    eps i * (past f i - past f (i+1)) = pref i (fun j => eps j*f j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pref_step,show i.succ+1 = i+2 by rfl,past_two,← ih,eps_next]
    ring

theorem past_rec {a f : ℕ → ℤ} {n : ℕ} {d : ℤ} (a₀ : a 0 = d) (a₁ : a 1 = d)
    (h₀ : f 0 = 0) (step : ∀ i < n, a (i+2) = a i + f i - f (i+1)) :
    ∀ i ≤ n+1, a i = d + past f i - past f (i+1) := by
  intro i hi
  induction i using Nat.twoStepInduction with
  | zero => simp [a₀]
  | one => simp [a₁,h₀]
  | more i ih _ =>
    rw [step _ (by omega),ih (by omega),past_two,show i+2+1 = i+1+2 by omega,past_two]
    ring

abbrev Grid := ℕ → ℕ → ℤ

def mass (w : Walk) (s : Grid) (i : ℕ) := pref w.p (s i)

def level (w : Walk) (s : Grid) (i k : ℕ) := past (mass w s) i + pref k (s i)
def gap (w : Walk) (s : Grid) (i k : ℕ) := level w s i k - level w s (i+1) k
def entering (w : Walk) (s : Grid) (i : ℕ) := gap w s i 0

theorem level_end (w : Walk) (s : Grid) (i : ℕ) :
    level w s i w.p = level w s (i+2) 0 := by simp [level,mass]

theorem gap_end (w : Walk) (s : Grid) (i : ℕ) :
    gap w s i w.p = entering w s (i+2) := by
  unfold gap entering
  rw [level_end,level_end]
  rfl

theorem entering_eq (w : Walk) (s : Grid) (i : ℕ) :
    entering w s i = past (mass w s) i - past (mass w s) (i+1) := by simp [entering,gap,level]

theorem gap_eq (w : Walk) (s : Grid) (i k : ℕ) :
    gap w s i k = entering w s i + pref k (s i) - pref k (s (i+1)) := by
  rw [entering_eq]
  unfold gap level
  ring

theorem entering_step (w : Walk) (s : Grid) (i : ℕ) :
    entering w s (i+2) = entering w s i + mass w s i - mass w s (i+1) :=
  (gap_end w s i).symm.trans (gap_eq _ _ _ _)

end BDR.Lower
