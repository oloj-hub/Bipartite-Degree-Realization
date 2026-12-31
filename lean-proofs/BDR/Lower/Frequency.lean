import BDR.Lower.Axis

/-!
# Recording all required equalities in one digit

A required test takes place at every meeting and at the end of each edge.
Their sum is a linear function of the signed steps. We obtain a coefficient
by running this function on a grid with a single 1.
-/
namespace BDR.Lower

def needed (w : Walk) (i t : ℕ) := t+1 = w.p ∨ w.meet i t = true

instance (w : Walk) (i t : ℕ) : Decidable (needed w i t) := by
  unfold needed; infer_instance

def testValue (w : Walk) (s : Grid) (i t : ℕ) : ℤ :=
  if needed w i t then gap w s i (t+1) else 0

def score (w : Walk) (s : Grid) :=
  pref w.last (fun i => pref w.p (testValue w s i))

def pulse (i t : ℕ) : Grid :=
  fun j k => if i = j ∧ t = k then 1 else 0

def freq (w : Walk) (i t : ℕ) := eps i * score w (pulse i t)
def tune (w : Walk) (s : Grid) : Grid := fun i t => freq w i t * s i t

/-- This is the total signed contribution to A. -/
def charge (w : Walk) (s : Grid) :=
  pref (w.last+1) (fun i => eps i * mass w s i)

variable {w : Walk} {s t : Grid}

structure LinearScore (L : Grid → ℤ) : Prop where
  add : ∀ x y : Grid, L (fun i j => x i j + y i j) = L x + L y
  mul : ∀ (b : ℤ) (x : Grid), L (fun i j => b * x i j) = b * L x

namespace LinearScore

variable {L M : Grid → ℤ}

theorem cell (i j : ℕ) : LinearScore (fun x => x i j) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem sub (h : LinearScore L) (k : LinearScore M) :
    LinearScore (fun x => L x - M x) := by
  constructor
  · intro x y; rw [h.add,k.add]; ring
  · intro b x; rw [h.mul,k.mul,mul_sub]

theorem plus (h : LinearScore L) (k : LinearScore M) :
    LinearScore (fun x => L x + M x) := by
  constructor
  · intro x y; rw [h.add,k.add]; ring
  · intro b x; rw [h.mul,k.mul,mul_add]

theorem sum (n : ℕ) (f : ℕ → Grid → ℤ) (h : ∀ i, LinearScore (f i)) :
    LinearScore (fun x => pref n (fun i => f i x)) := by
  constructor
  · intro x y
    simp only [fun i => (h i).add x y,pref_plus]
  · intro b x
    simp only [fun i => (h i).mul b x,pref_mul]

theorem totals (h : LinearScore L) (n : ℕ) (f : ℕ → Grid) :
    L (fun i j => pref n (fun k => f k i j)) = pref n (fun k => L (f k)) := by
  induction n with
  | zero => simpa using h.mul 0 0
  | succ n ih => simp only [pref_step,h.add,ih]

theorem tests (w : Walk) (i t : ℕ) : LinearScore (fun x => testValue w x i t) := by
  have u (a : ℕ) : LinearScore (fun x => level w x a (t+1)) := by
    apply plus
    · apply sum (a/2) (fun k x => mass w x (2*k+a%2))
      exact fun k => sum w.p (fun j x => x (2*k+a%2) j) (cell _)
    · exact sum (t+1) (fun j x => x a j) (cell _)
  by_cases v : needed w i t
  · simp only [testValue,if_pos v]
    exact (u i).sub (u (i+1))
  · simp only [testValue,if_neg v]
    exact ⟨by simp,by simp⟩

theorem all (w : Walk) : LinearScore (score w) := by
  apply sum w.last (fun i x => pref w.p (testValue w x i))
  exact fun i => sum w.p (fun t x => testValue w x i t) (tests w i)

end LinearScore

theorem score_congr (h : ∀ i ≤ w.last, ∀ j < w.p, s i j = t i j) :
    score w s = score w t := by
  have e (i k) (a : i ≤ w.last) (b : k ≤ w.p) : level w s i k = level w t i k :=
    congrArg₂ (· + ·) (past_eq (fun j hj => pref_eq (h j (by omega))))
      (pref_eq (fun j hj => h i a j (by omega)))
  apply pref_eq
  intro i hi
  apply pref_eq
  intro j hj
  simp only [testValue,gap,e i (j+1) (by omega) (by omega),e (i+1) (j+1) (by omega) (by omega)]

theorem score_eq (w : Walk) (s : Grid) : charge w (tune w s) = score w s := by
  let f (i t : ℕ) : Grid := fun j k => s i t * pulse i t j k
  let g (i : ℕ) : Grid := fun j k => pref w.p (fun t => f i t j k)
  have h : score w (fun j k => pref (w.last+1) (fun i => g i j k)) = score w s := by
    apply score_congr
    intro j hj k hk
    simp [g,f,pulse,pref,ite_and,mul_ite,Finset.sum_ite_irrel,
      show j < w.last+1 by omega,hk]
  have lin := LinearScore.all w
  rw [← h,lin.totals _ g]
  apply pref_eq
  intro i _
  dsimp only [g]
  rw [lin.totals _ (f i)]
  unfold mass
  rw [← pref_mul]
  apply pref_eq
  intro j _
  dsimp only [f,tune,freq]
  rw [lin.mul,← mul_assoc (eps i),← mul_assoc,eps_twice]
  ring

theorem charge_terminal (w : Walk) (s : Grid) : entering w s (w.last+1) = charge w s := by
  have h : eps (w.last+1) = 1 := by simp [Walk.last,eps]; omega
  rw [entering_eq,charge,← past_alt,h,one_mul]

end BDR.Lower
