import BDR.GridChosen
import BDR.GridData

/-!
# The three branches for the determinant tests

The tree consists of three paths with one common root. Depth zero
denotes that root, and the three visits at depth one are distinct.
The first path leads to the minimum gain. The other two paths end
in enclosing primary types at prescribed rows of the common interval.
All gain, count and loss parameters below are binary exponents.
-/

namespace BDR.Sharp.GridBranches
open GridCommon GridGrowth

variable {n H q T D P R : ℕ} {G : MarkedGrid n H q}
  {A : HeightArray G T} {r : Rows T (T^5) A.u}

/-- A raw primary type in the representative. -/
structure Raw where
  row : ℕ
  U : ℕ
  N : ℕ
  deriving DecidableEq

def Raw.Present (A : HeightArray G T) (p : Raw) : Prop :=
  p.row < T^5 ∧ p.U ≤ T^3 ∧ p.N ≤ T^3 ∧
    G.Primary (p.row+1) (A.I (12*T)).left (A.I (12*T)).right (2^p.U) (2^p.N)

def Raw.High (T P : ℕ) (p : Raw) : Prop := T+P ≤ p.U ∧ P ≤ p.N+T

def Raw.Edge (T : ℕ) (p c : Raw) : Prop := Neighbors p.row c.row ∧ c.U ≤ p.N+T

def Raw.Strong (T R : ℕ) (p c : Raw) : Prop := p.U+T ≤ c.N+R ∧ c.U+T ≤ p.N+R

def Raw.RootSigns (A : HeightArray G T) (P R : ℕ) (p : Raw) : Prop :=
  ∃ m e, (A.stock p.row).Signs m e ∧ 40*R ≤ m ∧ e+400*R ≤ P ∧ m ≤ T^3 ∧ e ≤ T^3

/-- An arm has length len in edges. -/
structure Arm where
  len : ℕ
  node : ℕ → Raw

structure Arm.Valid (A : HeightArray G T) (v : Arm) : Prop where
  present : ∀ i, i ≤ v.len → (v.node i).Present A
  edges : ∀ i, i < v.len → (v.node i).Edge T (v.node (i+1))

/-- The common requirements imposed before ordering. No reference
to a trajectory remains in these conditions. -/
structure Test (A : HeightArray G T) (P R x y UX UY : ℕ) where
  first : Arm
  second : Arm
  third : Arm
  size : 3 ≤ first.len ∧ 2 ≤ second.len ∧ 2 ≤ third.len ∧
    first.len + second.len + third.len ≤ 8*T
  start : second.node 0 = first.node 0 ∧ third.node 0 = first.node 0
  labels : first.Valid A ∧ second.Valid A ∧ third.Valid A
  high : (∀ k, k+1 < first.len → (first.node k).High T P) ∧
    (∀ k, k ≤ second.len → (second.node k).High T P) ∧
    (∀ k, k ≤ third.len → (third.node k).High T P)
  anchor : min (first.node (first.len-1)).U (first.node first.len).U = P ∧
    (first.node (first.len-1)).Strong T R (first.node first.len)
  root : (first.node 0).Strong T R (first.node 1)
  signs : (first.node 0).RootSigns A P R ∨ (first.node 1).RootSigns A P R
  margin : 1000*R ≤ P
  terminals : (second.node second.len).row = x ∧ (third.node third.len).row = y ∧
    (second.node second.len).U = UX ∧ (third.node third.len).U = UY

variable (B : A.Chosen) (a : Anchor T D (T^5) A.u B.U r)
  (E : EnclosingTypes A r a.P)

def atTime {m : ℕ} (B : A.Chosen) (p : Path T (T^5) A.u m) (t : ℕ) : Raw :=
  ⟨p.row t, B.U (p.row t) t, B.N (p.row t) t⟩

private theorem present {m : ℕ} (p : Path T (T^5) A.u m) (hm : m ≤ 8*T)
    {t : ℕ} (lo : 0 < t) (ht : t ≤ m) : (atTime B p t).Present A := by
  have ins := p.inside t ht
  obtain ⟨gain,count,_,primary,_⟩ := B.offers (p.row t) t (by omega) (by omega) lo (ht.trans hm)
  exact ⟨show p.row t < T^5 by omega,gain.trans (A.u_le_cube (by omega) (by omega)),
    count.trans (Nat.clog_le_of_le_pow (Nat.lt_pow_of_log_lt (by decide) A.size).le),primary⟩

private theorem edge {m : ℕ} (p : Path T (T^5) A.u m) (hm : m ≤ 8*T)
    {t : ℕ} (lo : 3 ≤ t) (ht : t ≤ m) : (atTime B p t).Edge T (atTime B p (t-1)) := by
  have near := p.step (t-1) (by omega)
  rw [show t-1+1 = t by omega] at near
  exact ⟨near,(p.ratios (D := 0) B.bins hm lo ht).1⟩

private theorem strong {m : ℕ} (p : Path T (T^5) A.u m) (hm : m ≤ 8*T)
    {t : ℕ} (lo : 3 ≤ t) (ht : t ≤ m) (cheap : p.Cheap D t) :
    (atTime B p t).Strong T (rho D*T) (atTime B p (t-1)) := by
  obtain ⟨fw,bw⟩ := p.ratios (D := D) B.bins hm lo ht
  refine ⟨bw cheap,?_⟩
  have := Nat.mul_le_mul_right T (show 2 ≤ rho D by unfold rho loss; omega)
  change p.gain B.U (t-1)+T ≤ B.N (p.row t) t + rho D*T
  omega

private def attach (k : ℕ) (v : Arm) : Arm :=
  ⟨a.t₀-k+v.len, fun i =>
    if i < a.t₀-k then atTime B r.Q (a.t₀-i) else v.node (i-(a.t₀-k))⟩

private theorem attach_valid {x k : ℕ} (lo : 7*T ≤ k) (hi : k ≤ 15*T/2)
    (visit : r.Q.row k = x) {v : Arm} (valid : v.Valid A) (start : (v.node 0).row = x)
    (gain : (v.node 0).U ≤ A.u x k) : (attach B a k v).Valid A := by
  have := a.root_time
  have := A.large
  constructor
  · intro i le
    dsimp only [attach] at le ⊢
    split
    · exact present B r.Q le_rfl (by omega) (by omega)
    · exact valid.present _ (by omega)
  · intro i lt
    dsimp only [attach] at lt ⊢
    by_cases before : i+1 < a.t₀-k
    · rw [if_pos (show i < a.t₀-k by omega),if_pos before,
        show a.t₀-(i+1) = a.t₀-i-1 by omega]
      exact edge B r.Q le_rfl (by omega) (by omega)
    by_cases after : a.t₀-k ≤ i
    · rw [if_neg (by omega),if_neg before,
        show i+1-(a.t₀-k) = i-(a.t₀-k)+1 by omega]
      exact valid.edges _ (by omega)
    rw [if_pos (by omega),if_neg before,show i+1-(a.t₀-k) = 0 by omega,
      show a.t₀-i = k+1 by omega]
    have near := r.Q.step k (by omega)
    have upper := (r.Q.bin_bounds B.bins le_rfl (t := k+1) (by omega) (by omega)).2.2
    change A.u (r.Q.row k) k ≤ _ at upper
    rw [visit] at near upper
    rw [← start] at near
    exact ⟨near,gain.trans upper⟩

private theorem attach_high (reg : Regular T D (T^5) A.u) (large : 30 ≤ T)
    {k i : ℕ} (lo : 7*T ≤ k) {v : Arm} (hi : a.t₀-k ≤ i → (v.node (i-(a.t₀-k))).High T a.P) :
    ((attach B a k v).node i).High T a.P := by
  dsimp only [attach]
  split
  · have := a.root_time
    obtain ⟨hu,hn⟩ := a.high_Q reg B.bins large (t := a.t₀-i) (by omega) (by omega)
    unfold Raw.High at *
    exact ⟨(Nat.add_comm _ _).trans_le hu, (Nat.le_add_right _ _).trans (hn.trans (Nat.le_add_right _ _))⟩
  · exact hi (by omega)

private theorem attach_end {k : ℕ} {v : Arm} :
    (attach B a k v).node (attach B a k v).len = v.node v.len := by
  simp [attach]

private def tailArm : Arm :=
  ⟨5*T-(a.chosen.b-1), fun i => atTime B a.chosen.A (5*T-i)⟩

private theorem tail_valid : (tailArm B a).Valid A := by
  have := a.chosen.time
  constructor
  · intro i hi
    dsimp only [tailArm] at hi ⊢
    exact present B _ (by omega) (by omega) (by omega)
  · intro i hi
    dsimp only [tailArm] at hi ⊢
    rw [show 5*T-(i+1) = 5*T-i-1 by omega]
    exact edge B _ (by omega) (by omega) (by omega)

private def mainArm : Arm := attach B a (E.time a.chosen.x) (tailArm B a)

private theorem main_valid : (mainArm B a E).Valid A := by
  obtain ⟨lo,hi,visit⟩ := E.visit _ a.chosen.left a.chosen.right
  have := A.large
  refine attach_valid B a lo hi visit (tail_valid B a) a.chosen.start ?_
  have inside := a.chosen.A.inside (5*T) le_rfl
  have gain := B.bins.upper _ (5*T) inside.1 inside.2 (by omega) (by omega)
  change B.U (a.chosen.A.row (5*T)) (5*T) ≤ _
  rw [a.chosen.start] at gain inside ⊢
  exact gain.trans (A.u_mono (by omega) (by omega) (by omega))

private theorem main_high (reg : Regular T D (T^5) A.u) (large : 30 ≤ T)
    (i : ℕ) (hi : i+1 < (mainArm B a E).len) :
    ((mainArm B a E).node i).High T a.P := by
  apply attach_high B a reg large (E.visit _ a.chosen.left a.chosen.right).1
  intro h
  dsimp only [mainArm,attach,tailArm] at hi ⊢
  have := a.chosen.time
  obtain ⟨gain,count⟩ := a.high_auxiliary B.bins
    (t := 5*T-(i-(a.t₀-E.time a.chosen.x))) (by omega) (by omega)
  exact ⟨(Nat.add_comm _ _).trans_le gain,count⟩

private theorem anchor_edge :
    let v := mainArm B a E
    min (v.node (v.len-1)).U (v.node v.len).U = a.P ∧
      (v.node (v.len-1)).Strong T (rho D*T) (v.node v.len) := by
  have := a.chosen.time
  have := A.large
  dsimp only [mainArm,attach,tailArm]
  rw [if_neg (by omega),if_neg (by omega),
    show 5*T-(a.t₀-E.time a.chosen.x+(5*T-(a.chosen.b-1))-1-(a.t₀-E.time a.chosen.x))
      = a.chosen.b by omega,
    show 5*T-(a.t₀-E.time a.chosen.x+(5*T-(a.chosen.b-1))-(a.t₀-E.time a.chosen.x))
      = a.chosen.b-1 by omega]
  exact ⟨a.attained,strong B a.chosen.A (by omega) (by omega) (by omega) a.chosen.cheap⟩

private def terminal (x : ℕ) : Arm :=
  attach B a (E.time x) ⟨0, fun _ => ⟨x,E.U x,E.N x⟩⟩

private theorem term_valid (large : 30 ≤ T) {x : ℕ} (hl : r.L ≤ x) (hr : x ≤ r.R) :
    (terminal B a E x).Valid A := by
  obtain ⟨lo,hi,visit⟩ := E.visit x hl hr
  have inside := r.Q.inside (E.time x) (by omega)
  rw [visit] at inside
  apply attach_valid B a lo hi visit _ rfl (E.gain x hl hr).2
  exact ⟨fun _ _ => ⟨show x < T^5 by omega,E.gain_le_cube large hl hr,E.count_le_cube hl hr,
    E.primary x hl hr⟩,fun _ h => (Nat.not_lt_zero _ h).elim⟩

private theorem term_high (reg : Regular T D (T^5) A.u) (large : 30 ≤ T)
    {x : ℕ} (hl : r.L ≤ x) (hr : x ≤ r.R) (i : ℕ) :
    ((terminal B a E x).node i).High T a.P := by
  apply attach_high B a reg large (E.visit x hl hr).1
  have := (E.count x hl hr).1
  exact fun _ => ⟨(E.gain x hl hr).1,show a.P ≤ E.N x+T by omega⟩

private theorem term_end (x : ℕ) :
    (terminal B a E x).node (terminal B a E x).len = ⟨x,E.U x,E.N x⟩ :=
  attach_end B a

private theorem root_signs (reg : Regular T D (T^5) A.u) (large : 1000000*rho D < T)
    {t : ℕ} (ht : 6*T+1 ≤ t) (ht' : t ≤ 8*T)
    (par : r.Q.row t % 2 = r.center.row % 2) :
    (atTime B r.Q t).RootSigns A a.P (rho D*T) := by
  let x := r.Q.row t
  have ins := r.Q.inside t ht'
  change 2 ≤ x ∧ x+2 < T^5 at ins
  obtain ⟨lo,hi,limit⟩ := r.near x (Finset.mem_image.mpr ⟨t,Finset.mem_Icc.mpr ⟨ht,ht'⟩,rfl⟩)
  have scale := limit par
  have left := r.center.floor reg (x := x-1) (t := T) (by omega) (by omega) (by omega)
  have right := r.center.floor reg (x := x+1) (t := T) (by omega) (by omega) (by omega)
  have supply : T/2*T ≤ mu A.u x (T+1) := le_min left right
  have cap : mu A.u x (T+1) ≤ T^3 := (min_le_right _ (A.u (x+1) T)).trans
    (A.u_le_cube (by omega) (by omega))
  have span := a.separation
  have : 1 ≤ rho D := by unfold rho loss; omega
  have many := Nat.mul_le_mul_right T (show 40*rho D + 1 ≤ T/2 by omega)
  have small := Nat.mul_le_mul_right T (show 800*rho D ≤ T by omega)
  rw [Nat.succ_mul,Nat.mul_assoc] at many
  rw [Nat.mul_assoc] at small
  exact ⟨_,_,A.stock_signs (i := x) (t := T+1) (by omega) (by omega) (by omega) le_rfl,
    by omega,by omega,by omega,A.u_le_cube (by omega) (by omega)⟩

private theorem choice_of_root (reg : Regular T D (T^5) A.u) (large : 1000000*rho D < T) :
    (atTime B r.Q a.t₀).RootSigns A a.P (rho D*T) ∨
    (atTime B r.Q (a.t₀-1)).RootSigns A a.P (rho D*T) := by
  have := a.root_time
  by_cases eq : r.Q.row a.t₀ % 2 = r.center.row % 2
  · exact .inl (root_signs B a reg large (by omega) (by omega) eq)
  · have near := r.Q.step (a.t₀-1) (by omega)
    rw [show a.t₀-1+1 = a.t₀ by omega] at near
    unfold Neighbors at near
    exact .inr (root_signs B a reg large (by omega) (by omega) (by omega))

/-- Build the three arms with arbitrary terminal rows from K. This
also allows x and y to coincide. Their visits are separate vertices. -/
theorem build (reg : Regular T D (T^5) A.u) (large : 1000000*rho D < T)
    {x y : ℕ} (hx : r.L ≤ x) (hx' : x ≤ r.R) (hy : r.L ≤ y) (hy' : y ≤ r.R) :
    Nonempty (Test A a.P (rho D*T) x y (E.U x) (E.U y)) := by
  have len := a.chosen.time
  have time := a.root_time
  have tx := E.visit _ hx hx'
  have ty := E.visit _ hy hy'
  have tm := E.visit _ a.chosen.left a.chosen.right
  have long : 30 ≤ T := by unfold rho loss at large; omega
  have m0 : (mainArm B a E).node 0 = atTime B r.Q a.t₀ := by
    dsimp only [mainArm,attach]
    rw [if_pos (by omega),Nat.sub_zero]
  have m1 : (mainArm B a E).node 1 = atTime B r.Q (a.t₀-1) := by
    dsimp only [mainArm,attach]
    rw [if_pos (by omega)]
  refine ⟨⟨mainArm B a E,terminal B a E x,terminal B a E y,?_,?_,
    ⟨main_valid B a E,term_valid B a E long hx hx',term_valid B a E long hy hy'⟩,
    ⟨main_high B a E reg long,fun k _ => term_high B a E reg long hx hx' k,
      fun k _ => term_high B a E reg long hy hy' k⟩,anchor_edge B a E,?_,?_,?_,?_⟩⟩
  · dsimp only [mainArm,terminal,attach,tailArm]
    omega
  · rw [m0]
    dsimp only [terminal,attach]
    rw [if_pos (by omega),if_pos (by omega),Nat.sub_zero]
    exact ⟨rfl,rfl⟩
  · rw [m0,m1]
    exact strong B _ le_rfl (by omega) (by omega) a.root_cheap
  · rw [m0,m1]
    exact choice_of_root B a reg large
  · have h := Nat.mul_le_mul_right T (show 2000*rho D ≤ T by omega)
    rw [Nat.mul_assoc] at h
    have := a.separation
    omega
  · rw [term_end,term_end]
    exact ⟨rfl,rfl,rfl,rfl⟩

end BDR.Sharp.GridBranches
