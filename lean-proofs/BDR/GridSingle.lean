import BDR.GridSample
import BDR.GridRealize
import BDR.GridOneEdge
import BDR.GridPacketBounds
import BDR.GridPrimary

/-!
# The single-edge test across superblocks

Keep the endpoint with many packet scales fixed. Only the opposite
endpoint needs to move. Two failures with the same neighboring row,
direction and primary type would place the two endpoints in the
required column order.
-/

namespace BDR.Sharp
open Finset GridCommon

variable {n H q T a : ℕ} {G : MarkedGrid n H q}

namespace Sample

def Single (S : Sample G T a) : Prop :=
  ∀ N, N ≤ 8*T → ∀ p : Path T (T^5) S.A.u N, ∀ A : Finset ℕ, A.card ≤ T →
    (∀ j ∈ A, 2*j+2 ≤ N) → ∀ x, Trajectory.LateCost (p.floorHeight (gridDepth T n))
      (A.filter (fun j => p.lowRow j = x))

/-- A local panel containing many reversible totals with both orders
of every difference available. -/
private def Corrections (G : MarkedGrid n H q) (x l h C W : ℕ) : Prop :=
  GridDifferences (fun _ : Unit => (1 : ℤ)) C W W
    (Available G (fun _ => x) (fun _ => l) (fun _ => h))

private theorem exchange {x y : GridVisit} {l r l' r' p p' N N' C W : ℕ}
    (left : Frame G x l r p N) (right : Frame G y l' r' p' N')
    (order : x.Edge y ∨ y.Edge x) (hc : 0 < C) (lp : 2*C ≤ p)
    (budget : 4*W ≤ p) (lo : W < p) (lo' : W < p')
    (first : p' ≤ N*C) (second : p ≤ N'*C) (stock : Corrections G x.row l r C W) :
    G.HasExchange := by
  obtain ⟨A, many, diam, realize⟩ := stock
  have count : 2*C ≤ A.card := by
    have le : 2100*C^2 < A.card := by exact_mod_cast many
    nlinarith [show C ≤ C^2 from Nat.le_pow (by decide)]
  have ne : A.Nonempty := card_pos.mp (by omega)
  let f (z : ℤ) := (z - A.min' ne).toNat
  have eq (z : ℤ) (hz : z ∈ A) : (f z : ℤ) = z - A.min' ne :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (A.min'_le z hz))
  have inj : Set.InjOn f A := by
    intro i hi j hj he
    have h := congrArg Int.ofNat he
    have := eq i hi
    have := eq j hj
    omega
  have near (i) (hi : i ∈ A) (j) (hj : j ∈ A) : f i ≤ f j + W := by
    have h : i-j ≤ W := by exact_mod_cast (abs_le.mp (diam i hi j hj)).2
    have := eq i hi
    have := eq j hj
    omega
  refine CorrectedEdge.exchange ⟨x,y,left.interior,right.interior,order,p,p',N,N',C,
    A.image f,hc,lp,by omega,first,second,by rw [card_image_of_injOn inj]; exact count,?_,?_,?_⟩
  · intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    have := near a ha b hb
    omega
  · intro h pos small i hi j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    obtain ⟨e,cost,ok,alt,_,bound⟩ := realize a ha b hb
    obtain ⟨V,hV⟩ := ok ()
    apply left.realize hV (B := 1) le_rfl small
    · have good := budget.trans (Nat.le_mul_of_pos_right p pos)
      have good' : 4*(W : ℝ) ≤ (p : ℝ)*h := by exact_mod_cast good
      linarith [bound ()]
    · have := near b hb a ha
      have := eq a ha
      have := eq b hb
      have := Nat.le_mul_of_pos_right p pos
      simp only [Fintype.sum_unique, one_mul] at alt
      rw [Nat.mul_comm h p, Int.natCast_sub (by omega), Nat.cast_add, Nat.cast_mul]
      change e () = a-b at alt
      omega
  · intro k _ small
    apply right.realize (GridSelection.empty_funded _ _ _ _ _) (B := 1) le_rfl small
    · simp; positivity
    · simp [mul_comm]

private def Framed (G : MarkedGrid n H q) (T a x E F : ℕ) : Prop :=
  ∃ l r p N, Frame G (superVisit T a x) l r p N ∧
    2^E ≤ p ∧ p ≤ 2^(T/10)*2^E ∧ 2^F ≤ 2^(T/10)*N

private abbrev Key (T : ℕ) := Fin (T^5) × Fin (T^5) × Fin (T^3+1) × Fin (T^3+1)

/-- The key does not store the corrections. They remain at the original
endpoint when the other endpoint is supplied by another superblock. -/
private def Obstacle (G : MarkedGrid n H q) (T a : ℕ) (e : Key T) : Prop :=
  let x := e.1.val
  let y := e.2.1.val
  let E := e.2.2.1.val
  let F := e.2.2.2.val
  GridGrowth.Neighbors x y ∧ Framed G T a y E F ∧
    ∀ b, (x+1 = y → b < a) → (y+1 = x → a < b) →
      Framed G T b y E F → G.HasExchange

private theorem capacity {p N E F ρ : ℕ} (hp : p ≤ 2^(T/10)*2^E)
    (hn : 2^F ≤ 2^(T/10)*N) (fit : E + 2*T ≤ F + ρ*T) : p ≤ N * (2^T)^ρ := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(T/10) from Nat.pow_pos (by decide))
  calc
    _ ≤ 2^(T/10) * (2^(T/10)*2^E) := Nat.mul_le_mul_left _ hp
    _ ≤ 2^F * (2^T)^ρ := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm T ρ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hn

private theorem frame (S : Sample G T a) (ht : 4096 ≤ T) (hq : 2^(3000*T) ≤ q)
    {x t : ℕ} (hx : 2 ≤ x ∧ x+2 < T^5) (low : 0 < t) (high : t ≤ 8*T)
    (many : T ≤ S.B.N x t) :
    S.B.U x t ≤ T^3 ∧ S.B.N x t ≤ T^3 ∧
      ∃ p N, Frame G (superVisit T a x) (S.R.panelLo x) (S.R.panelHi x) p N ∧
        2^(S.B.U x t) ≤ p ∧ p ≤ 2^(T/10)*2^(S.B.U x t) ∧ 2^(S.B.N x t) ≤ 2^(T/10)*N := by
  obtain ⟨up,bound,_,primary,_⟩ := S.B.offers x t (by omega) (by omega) low high
  have hi := up.trans (S.A.u_le_cube (by omega) (by omega))
  have count := bound.trans (Nat.clog_le_of_le_pow (Nat.lt_pow_of_log_lt (by decide) S.A.size).le)
  rw [S.root] at primary
  obtain ⟨p,N,hp,hp',hn,hf⟩ := S.R.frame ht S.A.size S.A.rows hq
    (by omega) (hi.trans (Nat.le_succ _)) many (count.trans (Nat.le_succ _)) primary
  exact ⟨hi,count,p,N,hf,hp,hp',hn⟩

private theorem obstacle_of_bins (S : Sample G T a) (ht : 4096 ≤ T)
    (hq : 2^(3000*T) ≤ q) {x y t Z ρ : ℕ}
    (hx : 2 ≤ x ∧ x+2 < T^5) (hy : 2 ≤ y ∧ y+2 < T^5) (adj : GridGrowth.Neighbors x y)
    (low : 2 ≤ t) (high : t ≤ 8*T) (nx : T ≤ S.B.N x t) (ny : T ≤ S.B.N y (t-1))
    (left : S.B.U y (t-1) + 2*T ≤ S.B.N x t + ρ*T)
    (right : S.B.U x t + 2*T ≤ S.B.N y (t-1) + ρ*T)
    (size : ρ*T + 1 ≤ S.B.U x t)
    (first : T + Z + 2 ≤ S.B.U x t) (second : T + Z + 2 ≤ S.B.U y (t-1))
    (stock : Corrections G (x+1) (S.R.panelLo x) (S.R.panelHi x) ((2^T)^ρ) (2^(T+Z))) :
    ∃ e, Obstacle G T a e := by
  obtain ⟨_,_,p,N,hf,lower,upper,count⟩ := S.frame ht hq hx (by omega) high nx
  obtain ⟨by₁,by₂,p',N',h',l',u',m'⟩ := S.frame ht hq hy (by omega) (by omega) ny
  refine ⟨(⟨x,by omega⟩,⟨y,by omega⟩,⟨_,Nat.lt_succ_of_le by₁⟩,
    ⟨_,Nat.lt_succ_of_le by₂⟩),adj,⟨_,_,p',N',h',l',u',m'⟩,?_⟩
  intro b l r other
  obtain ⟨l',r',p'',N'',h'',low',up',count'⟩ := other
  change Frame G (superVisit T b y) l' r' p'' N'' at h''
  have order : (superVisit T a x).Edge (superVisit T b y) ∨
      (superVisit T b y).Edge (superVisit T a x) := by
    rcases adj with he|he
    · exact Or.inl (he ▸ superVisit_edge T x (l he))
    · exact Or.inr (he ▸ superVisit_edge T y (r he))
  have big : 2 * (2^T)^ρ ≤ p := by
    rw [← Nat.pow_mul, Nat.mul_comm T ρ, Nat.mul_comm 2, ← Nat.pow_succ]
    exact (Nat.pow_le_pow_right (by decide) size).trans lower
  have budget : 4 * 2^(T+Z) ≤ p := by
    rw [Nat.mul_comm]
    have h := (Nat.pow_le_pow_right (by decide : 0 < 2) first).trans lower
    rwa [Nat.pow_add _ _ 2] at h
  have lt : 2^(T+Z) < p'' :=
    (Nat.pow_lt_pow_right (by decide) (show T+Z < S.B.U y (t-1) by omega)).trans_le low'
  have pos : 0 < 2^(T+Z) := Nat.pow_pos (by decide)
  exact exchange hf h'' order (by positivity) big budget (by omega) lt
    (capacity up' count left) (capacity upper count' right) stock

theorem packet_scale (S : Sample G T a) (hq : 2^(3000*T) ≤ q) {x t : ℕ}
    (hx : x < T^5) (time : t ≤ 10*T) :
    G.PacketScale (fun _ : Unit => x+1) (fun _ => S.R.panelLo x)
      (fun _ => S.R.panelHi x) T () (S.A.u x t) := by
  have reg := S.A.u_spec hx time
  have row : x+1 < H := by have := S.A.rows; omega
  have bound := S.A.entry_bounds hx time
  obtain ⟨l,r⟩ := S.A.nested (S.A.level_le hx time) le_rfl
  rw [S.root] at l r
  obtain ⟨lo,hi⟩ := S.R.in_panel (by have := S.A.large; omega) hq row
    (S.R.hc S.R.b S.R.hb)
  have inside : (S.R.panelInterval S.R.b).right < q := by
    rw [← S.root]
    have := S.A.right
    omega
  have mid : (S.A.entry x t).left ≤ (S.A.entry x t).right := by
    have := S.A.long (S.A.level_le hx time)
    have : 0 < (2^T)^2 := by positivity
    unfold HeightArray.entry
    omega
  refine ⟨(S.A.entry x t).left,(S.A.entry x t).right,row,by omega,?_,?_,reg.2.2⟩
  · exact lo.trans (G.mark_mono row l (by omega))
  · exact (G.mark_mono row r inside).trans hi

private theorem early_visits {W : Finset ℕ} {h : ℕ → ℕ} {j : ℕ}
    (cheap : Trajectory.Cheap h W j) :
    W.card ≤ 2*j ∧ 200*(101 + (h j - h (j-1))) ≤ (W.filter (fun i => i+24 ≤ j)).card := by
  obtain ⟨many,_,late,small⟩ := cheap
  have sub : W.filter (· ≤ j) ⊆ range (j+1) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  have le := card_le_card sub
  rw [card_range] at le
  have sj : W.filter (· ≤ j) ⊆ W.filter (fun i => i+24 ≤ j) ∪ Icc (j-23) j := by
    intro i hi
    obtain ⟨hwi,hij⟩ := mem_filter.mp hi
    rw [mem_union, mem_filter, mem_Icc]
    by_cases hi : i+24 ≤ j
    · exact Or.inl ⟨hwi,hi⟩
    · exact Or.inr ⟨by omega,hij⟩
  have remain := (card_le_card sj).trans (card_union_le _ _)
  rw [Nat.card_Icc] at remain
  omega

private theorem stock_of_cheap (S : Sample G T a) (ht : 4096 ≤ T)
    (hq : 2^(3000*T) ≤ q) {N x j : ℕ} {W : Finset ℕ} (hn : N ≤ 8*T)
    (p : Path T (T^5) S.A.u N) (few : W.card ≤ T)
    (inside : ∀ i ∈ W, 2*i+2 ≤ N ∧ p.lowRow i = x)
    (cheap : Trajectory.Cheap (p.floorHeight (gridDepth T n)) W j) :
    let f := p.floorHeight (gridDepth T n)
    let ρ := 101 + (f j - f (j-1))
    let Z := T*(f (j-2) - 10)
    Corrections G (x+1) (S.R.panelLo x) (S.R.panelHi x) ((2^T)^ρ) (2^(T+Z)) := by
  intro f ρ Z
  let E := W.filter (fun i => i+24 ≤ j)
  let bins := E.image f
  have inc : StrictMono f := p.floorStrict S.reg (by omega) hn
  have card : bins.card = E.card := card_image_of_injective _ inc.injective
  have many : 200*ρ ≤ bins.card := by rw [card]; exact (early_visits cheap).2
  have size : bins.card ≤ 2*T := by
    rw [card]
    exact (card_filter_le _ _).trans (by omega)
  unfold Corrections
  refine MarkedGrid.differences_of_packet_bins (Z := Z) (by omega : 200 ≤ T)
    (show 1 ≤ ρ by unfold ρ; omega) many size (by positivity)
    (by push_cast; exact le_rfl) (by push_cast; exact le_rfl) le_rfl (fun _ => .inl rfl) ?_
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  obtain ⟨hw,early⟩ := mem_filter.mp hi
  obtain ⟨end',eq⟩ := inside i hw
  have time := (p.lowTime_mem i).2.trans end'
  have hx : x < T^5 := by rw [← eq]; exact lt_of_le_of_lt (Nat.le_add_right _ 2) (p.inside _ time).2
  have feq : S.A.u x (p.lowTime i) / T = f i := by
    rw [← eq]
    unfold f Path.floorHeight
    rw [if_pos end']
    rfl
  have lt : i+22 ≤ j-2 := by omega
  have sep : f i + 22 ≤ f (j-2) := by
    have step (u : ℕ) : f i + u ≤ f (i+u) := by
      induction u with
      | zero => exact le_rfl
      | succ u ih => exact ih.trans_lt (inc (Nat.lt_succ_self _))
    exact (step 22).trans (inc.monotone lt)
  have bound : S.A.u x (p.lowTime i) ≤ Z := by
    have lo := Nat.lt_mul_div_succ (S.A.u x (p.lowTime i)) (by omega : 0 < T)
    rw [feq] at lo
    exact lo.le.trans (Nat.mul_le_mul_left T (by omega))
  exact ⟨(),_,bound,feq,S.packet_scale hq hx (by omega)⟩

private theorem obstacle_of_cheap (S : Sample G T a) (ht : 4096 ≤ T)
    (hq : 2^(3000*T) ≤ q) {N x j : ℕ} {W : Finset ℕ} (hn : N ≤ 8*T)
    (p : Path T (T^5) S.A.u N) (few : W.card ≤ T)
    (inside : ∀ i ∈ W, 2*i+2 ≤ N ∧ p.lowRow i = x)
    (cheap : Trajectory.Cheap (p.floorHeight (gridDepth T n)) W j) :
    ∃ e, Obstacle G T a e := by
  let f := p.floorHeight (gridDepth T n)
  let t := p.lowTime j
  let ρ := 101 + (f j - f (j-1))
  let Z := T*(f (j-2) - 10)
  have stock := S.stock_of_cheap ht hq hn p few inside cheap
  have lim := (early_visits (W := W) (j := j) (h := f) cheap).1
  obtain ⟨many,mem,_,small⟩ := cheap
  have cheap' : 1000000*ρ ≤ W.card := small
  obtain ⟨hj,eq⟩ := inside j mem
  have inc : StrictMono f := p.floorStrict S.reg (by omega) hn
  have old : j-2 ≤ f (j-2) := inc.id_le _
  have low : 2*j+1 ≤ t := (p.lowTime_mem _).1
  have high : t ≤ 2*j+2 := (p.lowTime_mem _).2
  have pair (i : ℕ) (hi : i ≤ j) :
      T*f i ≤ p.height (2*i+1) ∧ T*f i ≤ p.height (2*i+2) := by
    have h : T*f i ≤ p.height (p.lowTime i) := by
      unfold f Path.floorHeight
      rw [if_pos (by omega)]
      exact Nat.mul_div_le _ _
    rw [p.lowHeight] at h
    exact le_min_iff.mp h
  have lower := pair (j-2) (by omega)
  have prev := pair (j-1) (by omega)
  have cur := pair j le_rfl
  have mono := Nat.mul_le_mul_left T (inc.monotone (show j-2 ≤ j-1 by omega))
  have mono' := Nat.mul_le_mul_left T (inc.monotone (show j-1 ≤ j by omega))
  have l1 : T*f (j-2) ≤ p.height (t-1) := by
    rcases eq_or_lt_of_le low with e|lt
    · rw [show t-1 = 2*(j-1)+2 by omega]
      exact mono.trans prev.2
    · rw [show t-1 = 2*j+1 by omega]
      exact mono.trans (mono'.trans cur.1)
  have l2 : T*f (j-1) ≤ p.height (t-2) := by
    rcases eq_or_lt_of_le low with e|lt
    · rw [show t-2 = 2*(j-1)+1 by omega]; exact prev.1
    · rw [show t-2 = 2*(j-1)+2 by omega]; exact prev.2
  have l3 : T*f (j-2) ≤ p.height (t-1-2) := by
    rcases eq_or_lt_of_le low with e|lt
    · rw [show t-1-2 = 2*(j-2)+2 by omega]; exact lower.2
    · rw [show t-1-2 = 2*(j-1)+1 by omega]; exact mono.trans prev.1
  have top : p.height t < T*(f j+1) := by
    unfold f Path.floorHeight
    rw [if_pos hj]
    exact Nat.lt_mul_div_succ _ (by omega)
  have loss : ρ*T + T*f (j-1) = 101*T + T*f j := by
    unfold ρ
    rw [Nat.add_mul, Nat.mul_comm (f j - f (j-1)) T,
      Nat.mul_sub, Nat.add_assoc, Nat.sub_add_cancel mono']
  have gap : T*(f (j-2) - 10) + 10*T = T*f (j-2) := by
    rw [Nat.mul_comm 10 T, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hρ : 101*T ≤ ρ*T :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have ub : ρ*T + 12*T ≤ T*f (j-2) := by
    rw [← Nat.add_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at top
  obtain ⟨big,sm,count⟩ := p.bin_bounds S.B.bins hn (by omega : 2 ≤ t) (by omega)
  obtain ⟨big',sm',count'⟩ := p.bin_bounds S.B.bins hn (by omega : 2 ≤ t-1) (by omega)
  rw [show t-1-1 = t-2 by omega] at count'
  have step := p.step (t-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at step
  unfold Path.gain at big sm big' sm'
  rw [← eq] at stock
  apply obstacle_of_bins (ρ := ρ) (Z := Z) S ht hq (p.inside t (by omega))
    (p.inside (t-1) (by omega)) step (by omega : 2 ≤ t) (by omega)
    <;> first | exact stock | unfold Z; omega | omega

private theorem has_obstacle (S : Sample G T a) (ht : 4096 ≤ T)
    (hq : 2^(3000*T) ≤ q) (bad : ¬S.Single) : ∃ e, Obstacle G T a e := by
  unfold Single Trajectory.LateCost at bad
  push Not at bad
  obtain ⟨N,hn,p,A,few,bound,x,many,j,mem,late,small⟩ := bad
  have inside (i) (hi : i ∈ A.filter (fun i => p.lowRow i = x)) :
      2*i+2 ≤ N ∧ p.lowRow i = x := by
    obtain ⟨hi,eq⟩ := mem_filter.mp hi
    exact ⟨bound i hi,eq⟩
  exact S.obstacle_of_cheap ht hq hn p ((card_filter_le _ _).trans few) inside
    (j := j) ⟨many,mem,late,small⟩

private theorem collision {b : ℕ} {e : Key T} (lt : a < b)
    (s : Obstacle G T a e) (t : Obstacle G T b e) : G.HasExchange := by
  obtain ⟨adj,h₁,f₁⟩ := s
  obtain ⟨_,h₂,f₂⟩ := t
  rcases adj with forward|back
  · exact f₂ a (fun _ => lt) (by omega) h₁
  · exact f₁ b (by omega) (fun _ => lt) h₂

private theorem key_size (ht : 4096 ≤ T) : Fintype.card (Key T) ≤ 2^(9*T) := by
  simp only [Key, Fintype.card_prod, Fintype.card_fin]
  have small : T^3+1 ≤ 2^T := by
    have := MarkedGrid.bins_mul_eight (by omega : 16 ≤ T)
    omega
  have large : T^5 ≤ 2^(T+T) := by
    rw [show 5 = 2+3 from rfl, Nat.pow_add, Nat.pow_add]
    have sq := Nat.pow_le_pow_right (show 0 < T by omega) (show 2 ≤ 3 by decide)
    exact Nat.mul_le_mul (sq.trans (by omega)) (by omega)
  apply (Nat.mul_le_mul large (Nat.mul_le_mul large (Nat.mul_le_mul small small))).trans
  simp only [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Sample

/-- Each failing superblock determines a distinct key. Reusing a key
would move the other endpoint to the required side of the packet visit,
producing a balanced exchange. -/
theorem single_bound (ht : 4096 ≤ T) (hq : 2^(3000*T) ≤ q) (no : ¬G.HasExchange)
    (S : Finset ℕ) (F : ∀ a ∈ S, Sample G T a)
    (bad : ∀ a (ha : a ∈ S), ¬(F a ha).Single) : S.card ≤ 2^(9*T) := by
  choose key obs using fun a ha => (F a ha).has_obstacle ht hq (bad a ha)
  let f (i : ↥S) := key i.val i.property
  have inj : Function.Injective f := by
    intro i j eq
    have hi : Sample.Obstacle G T i.val (f i) := obs _ i.property
    have hj : Sample.Obstacle G T j.val (f j) := obs _ j.property
    rw [eq] at hi
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact (no (Sample.collision lt hi hj)).elim
    · exact Subtype.ext e
    · exact (no (Sample.collision gt hj hi)).elim
  rw [← Fintype.card_coe S]
  exact (Fintype.card_le_of_injective _ inj).trans (Sample.key_size ht)

end BDR.Sharp
