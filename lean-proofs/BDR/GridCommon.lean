import BDR.GridGrowth
import BDR.GridBands
import Mathlib.Order.Interval.Finset.Nat

/-!
# Two trajectories on a common interval

Use binary exponents throughout, so descent through two time steps
decreases the exponent by more than T. A penalty for distance from
the middle row gives the local minimum directly. A median of the low
visits of the first trajectory determines where the second one starts.
-/

namespace BDR.Sharp.GridCommon

open GridGrowth Finset

variable {T D H : ℕ} {u : ℕ → ℕ → ℕ}

/-- Rows run from 0 to H−1. At each two-step descent both steps go
to minimizing neighbors, and both neighbors are interior at the first
step. The final inequality is (20). -/
structure Regular (T D H : ℕ) (u : ℕ → ℕ → ℕ) : Prop where
  bound : ∀ x t, x < H → t ≤ 8*T → u x t ≤ D*T
  mono : ∀ x s t, x < H → s ≤ t → t ≤ 8*T → u x s ≤ u x t
  drop : ∀ x y t, 2 ≤ x → x+2 < H → t+2 ≤ 8*T → Neighbors x y →
    u y (t+1) = mu u x (t+2) → mu u y (t+1) + T < u x (t+2)

/-- A trajectory through time N, indexed by the original times. -/
structure Path (T H : ℕ) (u : ℕ → ℕ → ℕ) (N : ℕ) where
  row : ℕ → ℕ
  inside : ∀ t, t ≤ N → 2 ≤ row t ∧ row t + 2 < H
  step : ∀ t, t < N → Neighbors (row (t+1)) (row t)
  minimum : ∀ t, t < N → u (row t) t = mu u (row (t+1)) (t+1)
  increase : ∀ t, t+2 ≤ N → u (row t) t + T < u (row (t+2)) (t+2)

theorem Regular.path (d : Regular T D H u) {N x : ℕ} (hn : N ≤ 8*T)
    (hl : N+2 ≤ x) (hr : x+N+2 < H) : ∃ p : Path T H u N, p.row N = x := by
  induction N generalizing x with
  | zero =>
    exact ⟨⟨fun _ => x, fun _ _ => ⟨hl,hr⟩, by simp, by simp, by simp⟩,rfl⟩
  | succ N ih =>
    obtain ⟨y, near, eq⟩ : ∃ y, Neighbors x y ∧ u y N = mu u x (N+1) := by
      rcases min_choice (u (x-1) N) (u (x+1) N) with h|h
      · exact ⟨x-1, Or.inr (by omega), h.symm⟩
      · exact ⟨x+1, Or.inl rfl, h.symm⟩
    have adj := near
    unfold Neighbors at adj
    obtain ⟨p, hp⟩ := ih (x := y) (by omega) (by omega) (by omega)
    let f (a : ℕ) := if a ≤ N then p.row a else x
    have last : f (N+1) = x := if_neg (by omega)
    have prev : f N = y := (if_pos le_rfl).trans hp
    have inside (a) (ha : a ≤ N+1) : 2 ≤ f a ∧ f a + 2 < H := by
      unfold f
      split
      · exact p.inside _ (by omega)
      · omega
    have step (a) (ha : a < N+1) : Neighbors (f (a+1)) (f a) := by
      rcases (Nat.le_of_lt_succ ha).eq_or_lt with rfl|h
      · rw [last,prev]
        exact near
      · simpa only [f, if_pos (show a+1 ≤ N from h), if_pos h.le] using p.step a h
    have best (a) (ha : a < N+1) : u (f a) a = mu u (f (a+1)) (a+1) := by
      rcases (Nat.le_of_lt_succ ha).eq_or_lt with rfl|h
      · rw [last,prev]
        exact eq
      · simpa only [f, if_pos (show a+1 ≤ N from h), if_pos h.le] using p.minimum a h
    refine ⟨⟨f,inside,step,best,?_⟩,last⟩
    intro a ha
    rw [best a (by omega)]
    have bounds := inside (a+2) ha
    exact d.drop _ _ a bounds.1 bounds.2 (ha.trans hn) (step _ ha) (best _ ha)

namespace Path

variable {N : ℕ} (p : Path T H u N)

def height (t : ℕ) := u (p.row t) t

theorem displacement {s t : ℕ} (hs : s ≤ t) (ht : t ≤ N) :
    p.row s + s ≤ p.row t + t ∧ p.row t + s ≤ p.row s + t ∧
    (p.row s+s)%2 = (p.row t+t)%2 := by
  induction t with
  | zero => simp [Nat.eq_zero_of_le_zero hs]
  | succ t ih =>
    rcases hs.eq_or_lt with rfl|lt
    · exact ⟨le_rfl,le_rfl,rfl⟩
    have := ih (by omega) (by omega)
    have h := p.step t ht
    unfold Neighbors at h
    omega

/-- Any intermediate row has a visit in the same time window. -/
theorem crosses {s t x : ℕ} (hs : s ≤ t) (ht : t ≤ N)
    (hx : (p.row s ≤ x ∧ x ≤ p.row t) ∨ (p.row t ≤ x ∧ x ≤ p.row s)) :
    ∃ v, s ≤ v ∧ v ≤ t ∧ p.row v = x := by
  induction t with
  | zero => exact ⟨0,hs,le_rfl,by rw [Nat.eq_zero_of_le_zero hs] at hx; omega⟩
  | succ t ih =>
    by_cases eq : p.row (t+1) = x
    · exact ⟨_,hs,le_rfl,eq⟩
    have h := p.step t ht
    unfold Neighbors at h
    have hst : s ≤ t := by
      by_contra! bad
      rw [show s = t+1 by omega] at hx
      omega
    obtain ⟨v,hv,hv',he⟩ := ih hst (by omega) (by omega)
    exact ⟨v,hv,by omega,he⟩

theorem rise {s t : ℕ} (hs : s ≤ t) (ht : t ≤ N) (parity : s%2 = t%2) :
    p.height s + (t-s)/2*T ≤ p.height t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases hs.eq_or_lt with rfl|lt
    · simp
    have recu := ih (t-2) (by omega) (by omega) (by omega) (by omega)
    have hi := p.increase (t-2) (by omega)
    rw [show t-2+2 = t by omega] at hi
    rw [show (t-s)/2 = (t-2-s)/2+1 by omega, Nat.succ_mul]
    unfold height at *
    omega

end Path

/-- There is room for all descents used below, and no row within
twenty T can improve the middle-time height by more than T. -/
structure Center (T H : ℕ) (u : ℕ → ℕ → ℕ) where
  row : ℕ
  left : 20*T+2 ≤ row
  right : row + 20*T+2 < H
  localMin : ∀ x, x ≤ row + 20*T → row ≤ x + 20*T → u row (2*T) ≤ u x (2*T) + T

theorem Regular.center (d : Regular T D H u) (large : 30 ≤ T) (small : D ≤ T^2)
    (room : T^5 ≤ H) : Nonempty (Center T H u) := by
  have ample : 40*(D*T) + 40*T + 8 ≤ H := by
    have h := Nat.mul_le_mul_right T small
    rw [← Nat.pow_succ] at h
    have h₁ := Nat.mul_le_mul_left (T^3) (Nat.pow_le_pow_left large 2)
    rw [← Nat.pow_add, Nat.mul_comm (T^3) (30^2)] at h₁
    change D*T ≤ T^3 at h
    change 900*T^3 ≤ T^5 at h₁
    have h₂ : T ≤ T^3 := Nat.le_pow (by decide)
    omega
  let c := H/2
  let f (x : ℕ) := 20*u x (2*T) + (x-c) + (c-x)
  have hc : c < H := by unfold c; omega
  obtain ⟨i, hi, best⟩ := (range H).exists_min_image f ⟨c, mem_range.mpr hc⟩
  have h := best c (mem_range.mpr hc)
  have hc' := d.bound c (2*T) hc (by omega)
  unfold f at h
  have left : 20*T+2 ≤ i := by unfold c at *; omega
  have right : i+20*T+2 < H := by unfold c at *; omega
  refine ⟨⟨i,left,right,?_⟩⟩
  intro x hx hx'
  have h' := best x (mem_range.mpr (by omega))
  unfold f at h'
  omega

namespace Center

variable (c : Center T H u) (d : Regular T D H u)

def M := u c.row (2*T)

include d in
theorem path {x t : ℕ} (hx : x ≤ c.row + 10*T) (hx' : c.row ≤ x + 10*T)
    (ht : t ≤ 8*T) : ∃ p : Path T H u t, p.row t = x := by
  have := c.left
  have := c.right
  exact d.path ht (by omega) (by omega)

include d in
theorem floor {x t : ℕ} (hx : x ≤ c.row + 10*T) (hx' : c.row ≤ x + 10*T)
    (ht : t ≤ 8*T) : t/2*T ≤ u x t := by
  obtain ⟨p,hp⟩ := c.path d hx hx' ht
  have h := p.rise (s := t%2) (by omega) le_rfl (by omega)
  unfold Path.height at h
  rw [hp, show (t-t%2)/2 = t/2 by omega] at h
  omega

include d in
/-- Lower bound on the height along the path, in binary exponents. -/
theorem lower {x t : ℕ} (hx : x ≤ c.row + 10*T) (hx' : c.row ≤ x + 10*T)
    (hlo : 2*T ≤ t) (ht : t ≤ 8*T) :
    c.M + (t-2*T)/2*T ≤ u x t + T := by
  obtain ⟨p,hp⟩ := c.path d hx hx' ht
  let v := 2*T + t%2
  have hv : v ≤ t := by unfold v; omega
  have dist := p.displacement hv le_rfl
  have h := p.rise hv le_rfl (by unfold v; omega)
  have reach := p.inside v hv
  have bound := c.localMin (p.row v) (by omega) (by omega)
  have mono := d.mono (p.row v) (2*T) v (by omega) (by unfold v; omega) (by omega)
  unfold Path.height at h
  rw [hp, show (t-v)/2 = (t-2*T)/2 by unfold v; omega] at h
  unfold M
  omega

end Center

namespace Path

variable {N : ℕ} (p : Path T H u N)

/-- Pair j consists of times 2j+1 and 2j+2. -/
def lowTime (j : ℕ) :=
  if p.height (2*j+1) ≤ p.height (2*j+2) then 2*j+1 else 2*j+2

def lowRow (j : ℕ) := p.row (p.lowTime j)

theorem lowTime_mem (j : ℕ) : 2*j+1 ≤ p.lowTime j ∧ p.lowTime j ≤ 2*j+2 := by
  unfold lowTime
  split <;> omega

theorem lowHeight (j : ℕ) :
    p.height (p.lowTime j) = min (p.height (2*j+1)) (p.height (2*j+2)) := by
  unfold lowTime
  split <;> omega

/-- Record integer parts of pair minima as in the trajectory bounds.
Continue beyond the end by larger integers for global strict monotonicity. -/
def floorHeight (D j : ℕ) : ℕ :=
  if 2*j+2 ≤ N then p.height (p.lowTime j) / T else D+j+1

theorem floorBound (reg : Regular T D H u) (large : 30 ≤ T) (hn : N ≤ 8*T)
    {j : ℕ} (hj : 2*j+2 ≤ N) : p.floorHeight D j ≤ D := by
  have hm := (p.lowTime_mem j).2.trans hj
  have hx := p.inside _ hm
  have h := reg.bound (p.row (p.lowTime j)) _ (by omega) (hm.trans hn)
  rw [floorHeight, if_pos hj]
  exact (Nat.div_le_div_right h).trans (Nat.le_of_eq (Nat.mul_div_cancel _ (by omega)))

theorem floorStrict (reg : Regular T D H u) (large : 30 ≤ T) (hn : N ≤ 8*T) :
    StrictMono (p.floorHeight D) := by
  apply strictMono_nat_of_lt_succ
  intro j
  by_cases h : 2*(j+1)+2 ≤ N
  · have h₁ := p.increase (2*j+1) (by omega)
    have h₂ := p.increase (2*j+2) (by omega)
    rw [floorHeight, floorHeight, if_pos h, if_pos (show 2*j+2 ≤ N by omega),
      lowHeight, lowHeight, show 2*(j+1)+1 = 2*j+1+2 by omega,
      show 2*(j+1)+2 = 2*j+2+2 by omega]
    generalize he : min (p.height (2*j+1)) (p.height (2*j+2)) = a
    unfold height at *
    apply Nat.le_div_iff_mul_le (by omega : 0 < T) |>.mpr
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self a T
    omega
  · by_cases h' : 2*j+2 ≤ N
    · have h₀ := p.floorBound reg large hn h'
      simp only [floorHeight, if_neg h, if_pos h'] at h₀ ⊢
      omega
    · rw [floorHeight, floorHeight, if_neg h, if_neg h']
      omega

/-- Rows covered in a closed time interval. -/
def visited (a b : ℕ) := (Icc a b).image p.row

theorem covers {a b x y z : ℕ} (hb : b ≤ N)
    (hx : x ∈ p.visited a b) (hy : y ∈ p.visited a b) (hz : x ≤ z) (hz' : z ≤ y) :
    z ∈ p.visited a b := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  obtain ⟨as',bs⟩ := mem_Icc.mp hs
  obtain ⟨at',bt⟩ := mem_Icc.mp ht
  rcases le_total s t with h|h
  · obtain ⟨w,hw,hw',he⟩ := p.crosses h (bt.trans hb) (Or.inl ⟨hz,hz'⟩)
    exact mem_image.mpr ⟨_,mem_Icc.mpr ⟨as'.trans hw,hw'.trans bt⟩,he⟩
  · obtain ⟨w,hw,hw',he⟩ := p.crosses h (bs.trans hb) (Or.inr ⟨hz,hz'⟩)
    exact mem_image.mpr ⟨_,mem_Icc.mpr ⟨at'.trans hw,hw'.trans bs⟩,he⟩

end Path

private theorem median {S : Finset ℕ} (ne : S.Nonempty) (f : ℕ → ℕ) :
    ∃ k ∈ S, S.card ≤ 2*(S.filter (fun j => f j ≤ f k)).card ∧
      S.card ≤ 2*(S.filter (fun j => f k ≤ f j)).card := by
  let C := S.filter fun k => S.card ≤ 2*(S.filter (fun j => f j ≤ f k)).card
  have nc : C.Nonempty := by
    obtain ⟨a,ha,maxa⟩ := S.exists_max_image f ne
    refine ⟨a,mem_filter.mpr ⟨ha,?_⟩⟩
    rw [filter_true_of_mem maxa]
    omega
  obtain ⟨k,hk,least⟩ := C.exists_min_image f nc
  refine ⟨k,(mem_filter.mp hk).1,(mem_filter.mp hk).2,?_⟩
  let A := S.filter fun j => ¬ f k ≤ f j
  have sum : (S.filter (fun j => f k ≤ f j)).card + A.card = S.card :=
    card_filter_add_card_filter_not _
  by_cases hn : A.Nonempty
  · obtain ⟨a,ha,maxa⟩ := A.exists_max_image f hn
    have sub : A ⊆ S.filter (fun j => f j ≤ f a) := fun j hj =>
      mem_filter.mpr ⟨(mem_filter.mp hj).1,maxa j hj⟩
    have h : ¬ S.card ≤ 2*(S.filter (fun j => f j ≤ f a)).card :=
      fun h => (mem_filter.mp ha).2 (least a (mem_filter.mpr ⟨(mem_filter.mp ha).1,h⟩))
    have := card_le_card sub
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at sum
    omega

def early (T : ℕ) := Icc ((T+4)/2) (T-1)

def middle (T : ℕ) := Icc ((7*T+1)/2) (15*T/4-1)

def high (T : ℕ) := Icc (3*T) (4*T-1)

def overlap (P : Path T H u (2*T)) (Q : Path T H u (8*T)) :=
  (early T).filter fun j => P.lowRow j ∈ Q.visited (6*T+1) (8*T)

theorem early_pair {j : ℕ} (h : j ∈ early T) : T+4 ≤ 2*j+1 ∧ 2*j+2 ≤ 2*T := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp h
  omega

theorem middle_pair {j : ℕ} (h : j ∈ middle T) (large : 30 ≤ T) :
    7*T ≤ 2*j+1 ∧ 2*j+2 ≤ 15*T/2 := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp h
  omega

theorem high_pair {j : ℕ} (h : j ∈ high T) (large : 30 ≤ T) :
    6*T+1 ≤ 2*j+1 ∧ 2*j+2 ≤ 8*T := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp h
  omega

variable {P : Path T H u (2*T)} {Q : Path T H u (8*T)} {c : Center T H u}

theorem early_mem {j : ℕ} (hj : j ∈ early T) :
    P.lowRow j ∈ P.visited (T+4) (2*T) := by
  have := early_pair hj
  have := P.lowTime_mem j
  exact mem_image.mpr ⟨P.lowTime j,mem_Icc.mpr (by omega),rfl⟩

private theorem early_bounds (d : Regular T D H u) (hp : P.row (2*T) = c.row) {x : ℕ}
    (hx : x ∈ P.visited (T+4) (2*T)) :
    x ≤ c.row+T ∧ c.row ≤ x+T ∧ (x%2 = c.row%2 → u x (T+1) ≤ c.M) := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  have dist := P.displacement hi le_rfl
  refine ⟨by omega,by omega,fun parity => ?_⟩
  have inside := P.inside _ hi
  have low := d.mono (P.row t) (T+1) t (by omega) (by omega) (by omega)
  have rise := P.rise hi le_rfl (by omega)
  unfold Path.height at rise
  rw [hp] at rise
  unfold Center.M
  omega

/-- In a higher path reaching outside the early interval, at least
half the lower visits would lie on rows of the higher path. -/
private theorem confinement (large : 30 ≤ T) {k : ℕ}
    (hleft : (early T).card ≤ 2*((early T).filter (fun j => P.lowRow j ≤ P.lowRow k)).card)
    (hright : (early T).card ≤ 2*((early T).filter (fun j => P.lowRow k ≤ P.lowRow j)).card)
    (hq : Q.row (8*T) = P.lowRow k) (few : 2*(overlap P Q).card < (early T).card) :
    Q.visited (6*T+1) (8*T) ⊆ P.visited (T+4) (2*T) := by
  have last : P.lowRow k ∈ Q.visited (6*T+1) (8*T) :=
    mem_image.mpr ⟨8*T,mem_Icc.mpr ⟨by omega,le_rfl⟩,hq⟩
  intro x hx
  have lower : ∃ j ∈ early T, P.lowRow j ≤ x := by
    by_contra! h
    have sub : (early T).filter (fun j => P.lowRow j ≤ P.lowRow k) ⊆ overlap P Q := by
      intro j hj
      obtain ⟨hj,le⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj, Q.covers le_rfl hx last (h j hj).le le⟩
    have := card_le_card sub
    omega
  have upper : ∃ j ∈ early T, x ≤ P.lowRow j := by
    by_contra! h
    have sub : (early T).filter (fun j => P.lowRow k ≤ P.lowRow j) ⊆ overlap P Q := by
      intro j hj
      obtain ⟨hj,le⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj, Q.covers le_rfl last hx le (h j hj).le⟩
    have := card_le_card sub
    omega
  obtain ⟨j,hj,lo⟩ := lower
  obtain ⟨i,hi,up⟩ := upper
  exact P.covers le_rfl (early_mem hj) (early_mem hi) lo up

open Trajectory

/-- This absolute constant suffices for both counting estimates. -/
def commonConstant : ℕ := (16*higherConstant)^2

private theorem overlap_small (d : Regular T D H u) (large : 30 ≤ T)
    (small : commonConstant * D < T^2)
    (bands : Bands (P.floorHeight D) P.lowRow (overlap P Q) D) :
    2*(overlap P Q).card < (early T).card := by
  have count := higher_count (P.floorStrict d large (by omega)) bands
  have h : (16 * higherConstant * D.sqrt)^2 < T^2 := by
    rw [Nat.mul_pow, sq D.sqrt]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sqrt_le D)) small
  have lt : 16 * higherConstant * D.sqrt < T := by
    by_contra! bad
    exact h.not_ge (Nat.pow_le_pow_left bad 2)
  rw [Nat.mul_assoc] at lt
  rw [early, Nat.card_Icc]
  omega

private theorem many_rows (d : Regular T D H u) (large : 30 ≤ T) (pos : 1 ≤ D)
    (small : commonConstant * D < T^2)
    (test : ∀ i, LateCost (Q.floorHeight D) ((middle T).filter (fun j => Q.lowRow j = i))) :
    20 ≤ (Q.visited (7*T) (15*T/2)).card := by
  let rows := Q.visited (7*T) (15*T/2)
  have bounds (j) (hj : j ∈ middle T) : 0 ≤ Q.floorHeight D j ∧ Q.floorHeight D j ≤ D := by
    have := middle_pair hj large
    exact ⟨Nat.zero_le _, Q.floorBound d large le_rfl (by omega)⟩
  have cover (j) (hj : j ∈ middle T) : Q.lowRow j ∈ rows := by
    have := middle_pair hj large
    have := Q.lowTime_mem j
    exact mem_image.mpr ⟨Q.lowTime j,mem_Icc.mpr (by omega),rfl⟩
  have count := concentration (Q.floorStrict d large le_rfl) bounds cover (fun i _ => test i)
  change 20 ≤ rows.card
  by_contra! few
  have up := count.trans (Nat.mul_le_mul_right _ (show rows.card ≤ 19 by omega))
  have length : T ≤ 8*(middle T).card := by rw [middle, Nat.card_Icc]; omega
  have low := Nat.pow_le_pow_left length 2
  rw [Nat.mul_pow] at low
  unfold momentConstant at up
  have h : 3000000000000 ≤ commonConstant := by decide
  have := Nat.mul_le_mul_right D h
  omega

def Path.pair {N : ℕ} (p : Path T H u N) (j : ℕ) : Finset ℕ :=
  {p.row (2*j+1), p.row (2*j+2)}

theorem hit {j : ℕ} (hj : j ∈ overlap P Q) :
    ∃ i ∈ high T, P.lowRow j ∈ Q.pair i := by
  obtain ⟨t,ht,eq⟩ := mem_image.mp (mem_filter.mp hj).2
  obtain ⟨hl,hr⟩ := mem_Icc.mp ht
  let i := (t-1)/2
  refine ⟨i,mem_Icc.mpr (by unfold i; omega),?_⟩
  rw [← eq]
  rcases (show t = 2*i+1 ∨ t = 2*i+2 by unfold i; omega) with h|h
  · rw [h]; exact mem_insert_self _ _
  · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)

/-- Both low-visit bounds are used in their original, unrounded form
when invoking the configuration exclusions. -/
def Gap (P : Path T H u (2*T)) (Q : Path T H u (8*T)) (M : ℕ) : Prop :=
  (∀ j ∈ early T, P.height (P.lowTime j) ≤ M) ∧
  (∀ t, 6*T+1 ≤ t → t ≤ 8*T → M + T*T ≤ Q.height t)

theorem Gap.strict {M : ℕ} (h : Gap P Q M) (large : 30 ≤ T)
    {j i : ℕ} (hj : j ∈ overlap P Q) (hi : i ∈ high T) :
    P.floorHeight D j < Q.floorHeight D i := by
  have hj' := (mem_filter.mp hj).1
  have a := early_pair hj'
  have b := high_pair hi large
  have tm := Q.lowTime_mem i
  have lo := h.1 j hj'
  have up := h.2 (Q.lowTime i) (by omega) (by omega)
  rw [Path.floorHeight,Path.floorHeight,if_pos a.2,if_pos b.2]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < T)).mpr
  rw [Nat.succ_mul]
  have := Nat.div_mul_le_self (P.height (P.lowTime j)) T
  have := Nat.le_mul_of_pos_right T (by omega : 0 < T)
  omega

private theorem separation (d : Regular T D H u)
    (hp : P.row (2*T) = c.row) (hql : Q.row (8*T) ≤ c.row+T)
    (hqr : c.row ≤ Q.row (8*T)+T) : Gap P Q c.M := by
  constructor
  · intro j hj
    have bounds := early_pair hj
    have rise := P.rise bounds.2 le_rfl (by omega)
    rw [P.lowHeight]
    apply (min_le_right _ _).trans
    unfold Path.height at *
    rw [hp] at rise
    unfold Center.M
    omega
  · intro t hl hr
    have dist := Q.displacement hr le_rfl
    have lower := c.lower d (x := Q.row t) (t := t) (by omega) (by omega) (by omega) hr
    have h := Nat.mul_le_mul_right T (show T+1 ≤ (t-2*T)/2 by omega)
    rw [Nat.succ_mul] at h
    unfold Path.height
    omega

/-- K is exactly the interval visited by Q between times 7T and
⌊15T/2⌋. The estimates for the center can also be applied to any of
the auxiliary trajectories starting on these rows. -/
structure Rows (T H : ℕ) (u : ℕ → ℕ → ℕ) where
  center : Center T H u
  Q : Path T H u (8*T)
  L : ℕ
  R : ℕ
  length : L+19 ≤ R
  visit : ∀ x, L ≤ x ∧ x ≤ R ↔ x ∈ Q.visited (7*T) (15*T/2)
  near : ∀ x, x ∈ Q.visited (6*T+1) (8*T) →
    x ≤ center.row+T ∧ center.row ≤ x+T ∧ (x%2 = center.row%2 → u x (T+1) ≤ center.M)

theorem Rows.bounds (r : Rows T H u) (large : 30 ≤ T) {x : ℕ} (hl : r.L ≤ x) (hr : x ≤ r.R) :
    x ≤ r.center.row+T ∧ r.center.row ≤ x+T ∧
      (x%2 = r.center.row%2 → u x (T+1) ≤ r.center.M) := by
  apply r.near
  obtain ⟨t,ht,he⟩ := mem_image.mp ((r.visit x).mp ⟨hl,hr⟩)
  have := mem_Icc.mp ht
  exact mem_image.mpr ⟨t,mem_Icc.mpr (by omega),he⟩

/-- The trajectory exclusions needed for the common interval.
The first applies to every selection of low visits on a single row.
The last two are the terminal and suffix tests for a pair of paths. -/
structure Tests (T D H : ℕ) (u : ℕ → ℕ → ℕ) : Prop where
  single : ∀ N, N ≤ 8*T → ∀ p : Path T H u N, ∀ S : Finset ℕ, S.card ≤ T →
    (∀ j ∈ S, 2*j+2 ≤ N) → ∀ x, LateCost (p.floorHeight D) (S.filter (fun j => p.lowRow j = x))
  config : ∀ (P : Path T H u (2*T)) (Q : Path T H u (8*T)) (M : ℕ), Gap P Q M →
    Exclusions (P.floorHeight D) P.lowRow (Q.floorHeight D) Q.pair (overlap P Q) (high T)

private theorem bands (d : Regular T D H u) (large : 30 ≤ T)
    (tests : Tests T D H u) {M : ℕ} (gap : Gap P Q M) :
    Bands (P.floorHeight D) P.lowRow (overlap P Q) D := by
  have pairs (i : ℕ) : (Q.pair i).card ≤ 2 :=
    (card_insert_le _ _).trans (by rw [card_singleton])
  have one (V : Finset ℕ) (sub : V ⊆ overlap P Q) :
      ∀ x, LateCost (P.floorHeight D) (V.filter (fun j => P.lowRow j = x)) := by
    have s : V ⊆ early T := sub.trans (filter_subset _ _)
    apply tests.single _ (by omega) P V
    · apply (card_le_card s).trans
      rw [early,Nat.card_Icc]
      omega
    · exact fun j hj => (early_pair (s hj)).2
  exact bands_of_exclusions (Q.floorStrict d large le_rfl)
    (fun _ hi => Q.floorBound d large le_rfl (high_pair hi large).2)
    (fun _ hj _ hi => gap.strict large hj hi) pairs (fun _ hj => hit hj)
    one (tests.config P Q M gap)

/-- The common-rows lemma. The ratio bound uses one explicit absolute
constant, absorbing both the second moment and the overlap estimate. -/
theorem common_rows (d : Regular T D H u) (large : 30 ≤ T) (pos : 1 ≤ D)
    (room : T^5 ≤ H) (small : commonConstant * D < T^2) (tests : Tests T D H u) :
    Nonempty (Rows T H u) := by
  have hd : D ≤ T^2 := (Nat.le_mul_of_pos_left D (by decide : 0 < commonConstant)).trans small.le
  obtain ⟨c⟩ := d.center large hd room
  obtain ⟨P,hp⟩ := c.path d (x := c.row) (t := 2*T) (by omega) (by omega) (by omega)
  have ne : (early T).Nonempty := ⟨T-1,mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  obtain ⟨k,hk,hleft,hright⟩ := median ne P.lowRow
  obtain ⟨hkl,hkr,_⟩ := early_bounds d hp (early_mem hk)
  obtain ⟨Q,hq⟩ := c.path d (x := P.lowRow k) (t := 8*T) (by omega) (by omega) le_rfl
  have gap : Gap P Q c.M := separation d hp (by omega) (by omega)
  have few := overlap_small d large small (bands d large tests gap)
  have stay := confinement large hleft hright hq few
  have many := many_rows (Q := Q) d large pos small (tests.single _ le_rfl Q (middle T)
    (by rw [middle,Nat.card_Icc]; omega) (fun j hj => by have := middle_pair hj large; omega))
  let K := Q.visited (7*T) (15*T/2)
  have nonempty : K.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) many)
  let L := K.min' nonempty
  let R := K.max' nonempty
  have contained : K ⊆ Icc L R := fun x hx => mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
  have len := many.trans (card_le_card contained)
  rw [Nat.card_Icc] at len
  refine ⟨⟨c,Q,L,R,by omega,?_,fun _ hx => early_bounds d hp (stay hx)⟩⟩
  intro x
  exact ⟨fun h => Q.covers (by omega) (K.min'_mem nonempty) (K.max'_mem nonempty) h.1 h.2,
    fun hx => mem_Icc.mp (contained hx)⟩

end BDR.Sharp.GridCommon
