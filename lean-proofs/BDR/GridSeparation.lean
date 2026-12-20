import BDR.GridCommon

/-!
# Choosing the root, the anchor, and the intermediate scale

Work in binary exponents. Compare every other height in a short interval
of a path to obtain one edge with controlled loss. The intermediate
scale is a minimum taken over both endpoints. Hence both parities
start above its threshold on every auxiliary path.
-/

namespace BDR.Sharp.GridCommon
open GridGrowth Finset

variable {T H D n : ℕ} {u U N : ℕ → ℕ → ℕ}

/-- Primary gain and count exponents at positive times, with the
loss in (19) rounded up to one base-B unit. -/
structure Bins (T H : ℕ) (u U N : ℕ → ℕ → ℕ) : Prop where
  upper : ∀ x t, 2 ≤ x → x+2 < H → 0 < t → t ≤ 8*T → U x t ≤ u x t
  count : ∀ x t, 2 ≤ x → x+2 < H → 0 < t → t ≤ 8*T → mu u x t ≤ N x t + T
  drop : ∀ x y t, 2 ≤ x → x+2 < H → t+2 ≤ 8*T → Neighbors x y →
    u y (t+1) = mu u x (t+2) → mu u y (t+1) + T < U x (t+2)

def loss (D : ℕ) := 101 + D.sqrt

def rho (D : ℕ) := loss D + 50

namespace Path

variable (p : Path T H u n)

def gain (U : ℕ → ℕ → ℕ) (t : ℕ) := U (p.row t) t

def Cheap (D t : ℕ) : Prop := p.height t ≤ p.height (t-2) + loss D * T

theorem bin_bounds (b : Bins T H u U N) (hn : n ≤ 8*T) {t : ℕ} (ht : 2 ≤ t) (ht' : t ≤ n) :
    p.height (t-2) + T < p.gain U t ∧ p.gain U t ≤ p.height t ∧
      p.height (t-1) ≤ N (p.row t) t + T := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' ht
  have inside := p.inside _ ht'
  refine ⟨?_,b.upper _ _ inside.1 inside.2 (by omega) (by omega),?_⟩
  · change u (p.row s) s + T < U (p.row (s+2)) (s+2)
    rw [p.minimum _ (by omega)]
    exact b.drop _ _ _ inside.1 inside.2 (by omega) (p.step _ ht') (p.minimum _ ht')
  · change u (p.row (s+1)) (s+1) ≤ N (p.row (s+2)) (s+2) + T
    rw [p.minimum _ ht']
    exact b.count _ _ inside.1 inside.2 (by omega) (by omega)

/-- On any interval with more than √D two-step increases, one
increase has exponent at most `loss D * T`. -/
theorem find_cheap (d : Regular T D H u) (large : 30 ≤ T) (hn : n ≤ 8*T)
    {a m : ℕ} (room : a + 2*m ≤ n) (many : D.sqrt < m) :
    ∃ t, a+2 ≤ t ∧ t ≤ a+2*m ∧ p.Cheap D t := by
  by_contra! bad
  have total (k : ℕ) (hk : k ≤ m) : k*(loss D*T) ≤ p.height (a+2*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := bad (a+2*(k+1)) (by omega) (by omega)
      unfold Cheap at step
      rw [show a+2*(k+1)-2 = a+2*k by omega] at step
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans (le_of_not_ge step)
  have inside := p.inside _ room
  have cap := (total m le_rfl).trans (d.bound _ _ (by omega) (room.trans hn))
  rw [← Nat.mul_assoc] at cap
  have h := Nat.le_of_mul_le_mul_right cap (by omega : 0 < T)
  have h' := Nat.mul_le_mul many (show D.sqrt+1 ≤ loss D by unfold loss; omega)
  exact (Nat.lt_succ_sqrt D).not_ge (h'.trans h)

end Path

/-- The same quantitative hypothesis used for the common rows
gives the numerical margins for all the fixed powers in (30). -/
theorem scale_room (pos : 1 ≤ D) (small : commonConstant*D < T^2) :
    1000000*rho D < T := by
  have h : 1 ≤ D.sqrt := Nat.le_sqrt.mpr pos
  have bound : 1000000*rho D ≤ 16 * Trajectory.higherConstant * D.sqrt := by
    unfold rho loss Trajectory.higherConstant
    omega
  have h' : (16 * Trajectory.higherConstant * D.sqrt)^2 < T^2 := by
    rw [Nat.mul_pow, sq D.sqrt]
    exact (Nat.mul_le_mul_left _ (Nat.sqrt_le D)).trans_lt small
  exact bound.trans_lt (lt_of_not_ge (fun bad => h'.not_ge (Nat.pow_le_pow_left bad 2)))

/-- The path leading to an anchor ends at one of the common rows. -/
structure Candidate (T D H : ℕ) (u : ℕ → ℕ → ℕ) (r : Rows T H u) where
  x : ℕ
  left : r.L ≤ x
  right : x ≤ r.R
  A : Path T H u (5*T)
  start : A.row (5*T) = x
  b : ℕ
  time : 4*T+5 ≤ b ∧ 2*b ≤ 9*T
  cheap : A.Cheap D b

variable {r : Rows T H u}

namespace Candidate

def scale (w : Candidate T D H u r) (U : ℕ → ℕ → ℕ) :=
  min (w.A.gain U w.b) (w.A.gain U (w.b-1))

theorem exists_at (r : Rows T H u) (d : Regular T D H u) (large : 1000000*rho D < T)
    {x : ℕ} (hl : r.L ≤ x) (hr : x ≤ r.R) :
    ∃ w : Candidate T D H u r, w.x = x := by
  unfold rho loss at large
  obtain ⟨h₁,h₂,_⟩ := r.bounds (by omega) hl hr
  obtain ⟨p,hp⟩ := r.center.path d (x := x) (t := 5*T) (by omega) (by omega) (by omega)
  obtain ⟨t,lo,up,cheap⟩ := p.find_cheap d (by omega) (by omega)
    (a := 4*T+4) (m := T/10) (by omega) (by omega)
  exact ⟨⟨x,hl,hr,p,hp,t,⟨by omega,by omega⟩,cheap⟩,rfl⟩

variable (w : Candidate T D H u r)

theorem lower (d : Regular T D H u) (bins : Bins T H u U N) (large : 30 ≤ T) :
    2*r.center.M + T*T ≤ 2*w.scale U := by
  obtain ⟨h₁,h₂,_⟩ := r.bounds large w.left w.right
  have time := w.time
  have start := w.start
  have atEnd (t : ℕ) (ht : w.b-1 ≤ t) (ht' : t ≤ w.b) :
      r.center.M + T*T ≤ w.A.gain U t := by
    have dist := w.A.displacement (s := t-2) (t := 5*T) (by omega) le_rfl
    have low := r.center.lower d (x := w.A.row (t-2)) (t := t-2)
      (by omega) (by omega) (by omega) (by omega)
    have step := (w.A.bin_bounds bins (by omega) (t := t) (by omega) (by omega)).1
    unfold Path.height at step
    have scale := Nat.mul_le_mul_right T (show T ≤ (t-2-2*T)/2 by omega)
    omega
  have := atEnd w.b (by omega) le_rfl
  have := atEnd (w.b-1) le_rfl (by omega)
  unfold scale
  omega

/-- Both parities start above the common threshold. -/
theorem advance (bins : Bins T H u U N) (large : 100 ≤ T) {P t : ℕ}
    (hp : P ≤ w.scale U) (ht : 5*T-1 ≤ t) (ht' : t ≤ 5*T) :
    P + T/6*T ≤ w.A.height t := by
  have time := w.time
  have rise (a : ℕ) (ha : w.b-1 ≤ a) (ha' : a ≤ w.b)
      (par : a%2=t%2) (base : P ≤ w.A.gain U a) : P + T/6*T ≤ w.A.height t := by
    have start := base.trans (w.A.bin_bounds bins (by omega) (by omega) (by omega)).2.1
    have grow := w.A.rise (s := a) (by omega) ht' par
    have many := Nat.mul_le_mul_right T (show T/6 ≤ (t-a)/2 by omega)
    omega
  unfold scale at hp
  by_cases parity : w.b%2 = t%2
  · exact rise w.b (by omega) le_rfl parity (le_min_iff.mp hp).1
  · exact rise (w.b-1) le_rfl (by omega) (by omega) (le_min_iff.mp hp).2

end Candidate

/-- The intermediate exponent P and both designated edges. -/
structure Anchor (T D H : ℕ) (u U : ℕ → ℕ → ℕ) (r : Rows T H u) where
  P : ℕ
  t₀ : ℕ
  root_time : 31*T ≤ 4*t₀ ∧ t₀ ≤ 8*T
  root_cheap : r.Q.Cheap D t₀
  chosen : Candidate T D H u r
  attained : chosen.scale U = P
  separation : 2*r.center.M + T*T ≤ 2*P
  both : ∀ x, r.L ≤ x → x ≤ r.R → P+T/6*T ≤ min (u x (5*T)) (mu u x (5*T))
  high : ∀ x, r.L ≤ x → x ≤ r.R → P+5*T ≤ min (u x (5*T)) (mu u x (5*T))

/-- Select one cheap edge of Q and minimize jointly over the cheap
edges of all auxiliary paths. This gives the separation of (30). -/
theorem choose_anchor (r : Rows T H u) (d : Regular T D H u) (bins : Bins T H u U N)
    (large : 1000000*rho D < T) : Nonempty (Anchor T D H u U r) := by
  classical
  have big : 100 ≤ T := by unfold rho loss at large; omega
  have many : D.sqrt < T/10 := by unfold rho loss at large; omega
  obtain ⟨t,lo,up,cheap⟩ := r.Q.find_cheap d (by omega) le_rfl
    (a := 8*T-2*(T/10)) (by omega) many
  have possible : ∃ P, ∃ w : Candidate T D H u r, w.scale U = P := by
    obtain ⟨w,_⟩ := Candidate.exists_at r d large (x := r.L) le_rfl
      (by have := r.length; omega)
    exact ⟨_,w,rfl⟩
  let P := Nat.find possible
  obtain ⟨w,hw⟩ := Nat.find_spec possible
  have both (x : ℕ) (hl : r.L ≤ x) (hr : x ≤ r.R) :
      P + T/6*T ≤ min (u x (5*T)) (mu u x (5*T)) := by
    obtain ⟨v,rfl⟩ := Candidate.exists_at r d large hl hr
    have least : P ≤ v.scale U := Nat.find_min' possible ⟨v,rfl⟩
    have endpoint := v.advance bins big least (t := 5*T) (by omega) le_rfl
    have penult := v.advance bins big least (t := 5*T-1) le_rfl (by omega)
    have prev := v.A.minimum (5*T-1) (by omega)
    rw [show 5*T-1+1 = 5*T by omega,v.start] at prev
    unfold Path.height at endpoint penult
    rw [v.start] at endpoint
    rw [prev] at penult
    exact le_min endpoint penult
  refine ⟨⟨P,t,⟨by omega,by omega⟩,cheap,w,hw,?_,both,?_⟩⟩
  · change _ ≤ 2 * Nat.find possible
    rw [← hw]
    exact w.lower d bins (by omega)
  · intro x hl hr
    have := Nat.mul_le_mul_right T (show 5 ≤ T/6 by omega)
    exact (Nat.add_le_add_left this P).trans (both x hl hr)

namespace Path

variable (p : Path T H u n)

theorem after {s t P : ℕ} (hs : 1 ≤ s) (hst : s ≤ t+1) (ht : t ≤ n)
    (pair : P ≤ min (p.height s) (p.height (s-1))) : P ≤ p.height t := by
  by_cases eq : s%2 = t%2
  · have := p.rise (s := s) (by omega) ht eq
    omega
  · have := p.rise (s := s-1) (by omega) ht (by omega)
    omega

/-- Each non-root edge needs only the forward ratio. A cheap edge
also controls the opposite ratio, as required at the root and anchor. -/
theorem ratios (bins : Bins T H u U N) (hn : n ≤ 8*T) {t : ℕ} (ht : 3 ≤ t) (ht' : t ≤ n) :
    p.gain U (t-1) ≤ N (p.row t) t + T ∧
    (p.Cheap D t → p.gain U t + T ≤ N (p.row (t-1)) (t-1) + rho D*T) := by
  have b := (p.bin_bounds bins hn (t := t) (by omega) ht').2
  have a := (p.bin_bounds bins hn (t := t-1) (by omega) (by omega)).2
  rw [show t-1-1 = t-2 by omega] at a
  refine ⟨a.1.trans b.2,fun cheap => ?_⟩
  unfold Cheap at cheap
  rw [rho, Nat.add_mul]
  omega

end Path

namespace Anchor

variable (a : Anchor T D H u U r)

theorem high_Q (d : Regular T D H u) (bins : Bins T H u U N) (large : 30 ≤ T)
    {t : ℕ} (ht : 7*T+1 ≤ t) (ht' : t ≤ 8*T) :
    a.P+T ≤ r.Q.gain U t ∧ a.P+T ≤ N (r.Q.row t) t := by
  let x := r.Q.row (7*T)
  have mem : x ∈ r.Q.visited (7*T) (15*T/2) :=
    mem_image.mpr ⟨7*T,mem_Icc.mpr ⟨le_rfl,by omega⟩,rfl⟩
  obtain ⟨hl,hr⟩ := (r.visit x).mpr mem
  obtain ⟨lo,up⟩ := le_min_iff.mp (a.high x hl hr)
  have ins := r.Q.inside (7*T) (by omega)
  change 2 ≤ x ∧ x+2 < H at ins
  have mono := d.mono x (5*T) (7*T) (by omega) (by omega) (by omega)
  have mm : mu u x (5*T) ≤ mu u x (7*T) :=
    min_le_min (d.mono _ _ _ (by omega) (by omega) (by omega))
      (d.mono _ _ _ (by omega) (by omega) (by omega))
  have prev := r.Q.minimum (7*T-1) (by omega)
  rw [show 7*T-1+1 = 7*T by omega] at prev
  have base : a.P+5*T ≤ min (r.Q.height (7*T)) (r.Q.height (7*T-1)) :=
    le_min (lo.trans mono) (up.trans (mm.trans_eq prev.symm))
  have := r.Q.after (t := t-2) (by omega) (by omega) (by omega) base
  have := r.Q.after (t := t-1) (by omega) (by omega) (by omega) base
  have := r.Q.bin_bounds bins le_rfl (t := t) (by omega) ht'
  omega

theorem high_auxiliary (bins : Bins T H u U N) {t : ℕ}
    (ht : a.chosen.b+1 ≤ t) (ht' : t ≤ 5*T) :
    a.P+T ≤ a.chosen.A.gain U t ∧ a.P ≤ N (a.chosen.A.row t) t + T := by
  have time := a.chosen.time
  have base : a.P ≤ min (a.chosen.A.height a.chosen.b) (a.chosen.A.height (a.chosen.b-1)) := by
    rw [← a.attained]
    exact min_le_min
      (a.chosen.A.bin_bounds bins (by omega) (by omega) (by omega)).2.1
      (a.chosen.A.bin_bounds bins (by omega) (by omega) (by omega)).2.1
  have := a.chosen.A.after (t := t-2) (by omega) (by omega) (by omega) base
  have := a.chosen.A.after (t := t-1) (by omega) (by omega) (by omega) base
  have := a.chosen.A.bin_bounds bins (by omega) (t := t) (by omega) ht'
  omega

end Anchor

end BDR.Sharp.GridCommon
