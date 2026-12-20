import BDR.GridHighLabels
import BDR.GridSingle
import Mathlib.Tactic.FinCases

/-! # Bounds for extracting high-path labels

At a time after a full pair, the earlier visit of the same parity
bounds the current height. Two steps of descent yield a lower bound
on the current primary gain, and one step supplies its count.
-/

namespace BDR.Sharp
open Finset GridCommon Trajectory

namespace GridCommon.Path

variable {T D H N j t : ℕ} {u U C : ℕ → ℕ → ℕ} (p : Path T H u N)

theorem floor_le_height (hj : 2*j+2 ≤ N) (ht : 2*j+1 ≤ t) (ht' : t ≤ N) :
    T * p.floorHeight D j ≤ p.height t := by
  rw [floorHeight,if_pos hj]
  refine (Nat.mul_div_le _ _).trans ?_
  rw [lowHeight]
  by_cases parity : (2*j+1)%2 = t%2
  · have h := p.rise ht ht' parity
    omega
  · have h := p.rise (show 2*j+2 ≤ t by omega) ht' (by omega)
    omega

theorem low_height_lt (ht : 0 < T) (hj : 2*j+2 ≤ N) :
    p.height (p.lowTime j) < T*(p.floorHeight D j + 1) := by
  rw [floorHeight,if_pos hj]
  exact Nat.lt_mul_div_succ _ ht

theorem floor_bins (bins : Bins T H u U C) (hn : N ≤ 8*T) (ht : 2*j+3 ≤ t) (ht' : t ≤ N) :
    T*p.floorHeight D j + T < U (p.row t) t ∧
    T*p.floorHeight D j ≤ C (p.row t) t + T := by
  obtain ⟨a,_,b⟩ := p.bin_bounds bins hn (by omega : 2 ≤ t) ht'
  exact ⟨(Nat.add_le_add_right (p.floor_le_height (by omega) (by omega) (by omega)) _).trans_lt a,
    (p.floor_le_height (by omega) (by omega) (by omega)).trans b⟩

theorem forward_count (bins : Bins T H u U C) (hn : N ≤ 8*T) (ht : 2 ≤ t) (ht' : t ≤ N) :
    U (p.row (t-1)) (t-1) ≤ C (p.row t) t + T := by
  have row := p.inside (t-1) (by omega)
  exact (bins.upper _ _ row.1 row.2 (by omega) (by omega)).trans (p.bin_bounds bins hn ht ht').2.2

end GridCommon.Path

open Trajectory.HighConfig

namespace Sample

variable {n H q T a M : ℕ} {G : MarkedGrid n H q}
variable {W : Sample G T a}

private structure Labeled (W : Sample G T a) {N : ℕ} (p : Path T (T^5) W.A.u N) where
  tag : ℕ → Tag T
  row : ∀ t, 0 < t → t ≤ N → layer (tag t) = p.row t
  U : ∀ t, 0 < t → t ≤ N → gain (tag t) = W.B.U (p.row t) t
  C : ∀ t, 0 < t → t ≤ N → count (tag t) = W.B.N (p.row t) t
  offers : ∀ t, 0 < t → t ≤ N →
    G.Primary (layer (tag t)+1) (W.R.panelInterval W.R.b).left (W.R.panelInterval W.R.b).right
      (2^gain (tag t)) (2^count (tag t))

private theorem labeled (W : Sample G T a) {N : ℕ} (p : Path T (T^5) W.A.u N)
    (hn : N ≤ 8*T) : Nonempty (Labeled W p) := by
  have one (t : ℕ) : ∃ x : Tag T, 0 < t → t ≤ N →
      layer x = p.row t ∧ gain x = W.B.U (p.row t) t ∧ count x = W.B.N (p.row t) t ∧
      G.Primary (layer x+1) (W.R.panelInterval W.R.b).left (W.R.panelInterval W.R.b).right
        (2^gain x) (2^count x) := by
    have any := p.inside 0 (Nat.zero_le _)
    by_cases h : 0 < t ∧ t ≤ N
    · have hr := p.inside t h.2
      obtain ⟨ub,nb,_,primary,_⟩ := W.B.offers (p.row t) t (by omega) (by omega) h.1 (by omega)
      have nu := W.A.u_le_cube (by omega : p.row t < T^5) (by omega : t ≤ 10*T)
      have nn : Nat.clog 2 n ≤ T^3 := Nat.clog_le_of_le_pow
        (Nat.lt_pow_of_log_lt (by decide) W.A.size).le
      rw [W.root] at primary
      exact ⟨⟨⟨p.row t,by omega⟩,⟨W.B.U (p.row t) t,by omega⟩,⟨W.B.N (p.row t) t,by omega⟩⟩,
        fun _ _ => ⟨rfl,rfl,rfl,primary⟩⟩
    · exact ⟨⟨⟨0,by omega⟩,⟨0,by omega⟩,⟨0,by omega⟩⟩,fun l r => (h ⟨l,r⟩).elim⟩
  choose tag spec using one
  exact ⟨tag,fun t l r => (spec t l r).1,fun t l r => (spec t l r).2.1,
    fun t l r => (spec t l r).2.2.1,fun t l r => (spec t l r).2.2.2⟩

namespace Labeled

variable {N t j D k i : ℕ} {p : Path T (T^5) W.A.u N} (V : Labeled W p)
    (hn : N ≤ 8*T)
include hn

private theorem lower (ht : 2*j+3 ≤ t) (ht' : t ≤ N) (big : 2 ≤ p.floorHeight D j) :
    T ≤ count (V.tag t) ∧ T*(p.floorHeight D j-2) ≤ gain (V.tag t) ∧
      T*(p.floorHeight D j-2) + T/10 ≤ count (V.tag t) := by
  rw [V.U _ (by omega) ht',V.C _ (by omega) ht']
  have hb := Nat.mul_le_mul_left T big
  have eq := Nat.mul_sub T (p.floorHeight D j) 2
  have := p.floor_bins (D := D) W.B.bins hn ht ht'
  omega

private theorem upper (ht : 0 < T) (hj : 2*j+2 ≤ N) :
    gain (V.tag (p.lowTime j)) + T/10 ≤ T*(p.floorHeight D j+3) := by
  have tm := p.lowTime_mem j
  have row := p.inside _ (tm.2.trans hj)
  rw [V.U _ (by omega) (by omega)]
  have hg : W.B.U (p.row (p.lowTime j)) (p.lowTime j) ≤ p.height (p.lowTime j) :=
    W.B.bins.upper _ _ row.1 row.2 (by omega) (by omega)
  have hb := p.low_height_lt (D := D) ht hj
  rw [Nat.mul_succ] at hb
  rw [Nat.mul_add]
  omega

private theorem before (ht : 2 ≤ t) (ht' : t ≤ N) :
    gain (V.tag (t-1)) + 2*(T/10) ≤ 2*T + count (V.tag t) := by
  rw [V.U _ (by omega) (by omega),V.C _ (by omega) ht']
  have := p.forward_count W.B.bins hn ht ht'
  omega

omit hn in
private theorem adjacent (ht : 2 ≤ t) (ht' : t ≤ N) :
    layer (V.tag t)+1 = layer (V.tag (t-1)) ∨ layer (V.tag (t-1))+1 = layer (V.tag t) := by
  rw [V.row _ (by omega) (by omega),V.row _ (by omega) (by omega)]
  have h := p.step (t-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at h
  exact h

private theorem loss (ht : 0 < T) (hj : 2*j+2 ≤ N) (hi : i < j)
    (hk : 101 + (p.floorHeight D j - p.floorHeight D i) ≤ k) :
    Plan.Loss T k (V.tag (p.lowTime j)) (V.tag (p.lowTime j - 1)) := by
  have tm := p.lowTime_mem j
  have fk := Nat.mul_le_mul_left T
    (show p.floorHeight D j + 101 ≤ k + p.floorHeight D i by omega)
  rw [Nat.mul_add,Nat.mul_add] at fk
  have one := Nat.mul_le_mul_left T (show 101 ≤ k by omega)
  have prior := p.floor_le_height (D := D) (by omega : 2*i+2 ≤ N)
      (by omega : 2*i+1 ≤ p.lowTime j-2) (by omega)
  have supply := (p.bin_bounds W.B.bins hn (by omega : 2 ≤ p.lowTime j-1) (by omega)).2.2
  rw [show p.lowTime j-1-1 = p.lowTime j-2 by omega] at supply
  have lh := V.upper (D := D) hn ht hj
  rw [Nat.mul_add] at lh
  have rh := V.before hn (by omega : 2 ≤ p.lowTime j) (by omega)
  constructor
  · rw [V.C _ (by omega) (by omega)]
    omega
  · omega

end Labeled

private structure Trace (W : Sample G T a) where
  ht : 4096 ≤ T
  hq : 2^(3000*T) ≤ q
  P : Path T (T^5) W.A.u (2*T)
  Q : Path T (T^5) W.A.u (8*T)
  M : ℕ
  sep : Gap P Q M
  L : Labeled W P
  H' : Labeled W Q
  Z : HighConfig (P.floorHeight (gridDepth T n)) P.lowRow (Q.floorHeight (gridDepth T n))
    Q.pair (overlap P Q) (high T)

namespace Trace
noncomputable section
variable (X : Trace W) {i j t : ℕ}

private abbrev h (j : ℕ) := X.P.floorHeight (gridDepth T n) j
private abbrev g (j : ℕ) := X.Q.floorHeight (gridDepth T n) j
private theorem inc : StrictMono X.h :=
  X.P.floorStrict W.reg (by have := X.ht; omega) (by omega)
private theorem inc' : StrictMono X.g :=
  X.Q.floorStrict W.reg (by have := X.ht; omega) le_rfl

private theorem gap (hj : j ∈ overlap X.P X.Q) (hi : i ∈ high T) : X.h j + 6 ≤ X.g i := by
  have ht := X.ht
  have a := early_pair (mem_filter.mp hj).1
  have b := high_pair hi (by omega)
  have tm := X.Q.lowTime_mem i
  have low := X.sep.1 j (mem_filter.mp hj).1
  have up := X.sep.2 (X.Q.lowTime i) (by omega) (by omega)
  rw [h,g,Path.floorHeight,Path.floorHeight,if_pos a.2,if_pos b.2]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < T)).mpr
  rw [Nat.add_mul]
  have := Nat.div_mul_le_self (X.P.height (X.P.lowTime j)) T
  have := Nat.mul_le_mul_right T ht
  omega

private def last := (X.Z.V.image X.Z.site).max' ⟨_,X.Z.occupied⟩
private def start := 2*X.Z.l + 3
private def finish := X.Q.lowTime (X.last+1)
private def special := X.Q.lowTime (X.Z.i+1)
private def attach := X.P.lowTime X.Z.anchor
private def assigned (j : ℕ) :=
  if X.P.lowRow j = X.Q.row (2*X.Z.site j + 1) then 2*X.Z.site j + 1 else 2*X.Z.site j + 2

/-- Number the path in reverse time. Its initial visit is the only
high-path vertex outside the suffix. For the nonterminal case, only
the vertices at or after the distinguished time need the stronger
bound. Using pair i−1 for the lift suffices since i ≥ i₀+3. -/
private def plan : Plan where
  len := X.finish-X.start
  s := X.finish-(X.start+1)
  d := X.finish-X.special
  a := X.finish-(X.assigned X.Z.anchor-1)
  v := X.finish-X.assigned X.Z.middle
  qpos := X.finish-X.Q.lowTime (X.Z.l+1)
  ref := X.g (X.Z.l+1)+3
  top := X.g (X.last+1)+3
  lift := X.g (X.Z.i-1)-2
  high := X.Z.highExp
  low := X.Z.gainExp
  anchor := X.h X.Z.anchor + 3
  k := X.Z.k
  rho := X.Z.ρ
  signs := T*X.h (X.Z.middle-1)-1
  size := T*X.Z.sizeExp
  packets := X.Z.V.card/4
  cutoff := T*(X.h X.Z.early+1)

private def tag (i : ℕ) : Tag T :=
  if i ≤ X.plan.len then X.H'.tag (X.finish-i)
  else if i = X.plan.len+1 then X.L.tag X.attach else X.L.tag (X.attach-1)

private theorem ends : 3*T ≤ X.Z.l ∧ X.Z.r+1 ≤ 4*T := by
  have := mem_Icc.mp X.Z.data.ends.1
  have := mem_Icc.mp X.Z.data.ends.2
  have := X.ht
  omega

private theorem last_mem : X.last ∈ X.Z.V.image X.Z.site :=
  max'_mem _ _

private theorem order : X.Z.l+4 ≤ X.Z.i ∧ X.Z.i ≤ X.last ∧ X.last < X.Z.r := by
  obtain ⟨j,hj,eq⟩ := mem_image.mp X.Z.occupied
  obtain ⟨k,hk,last⟩ := mem_image.mp X.last_mem
  have first := X.Z.data.assigned j hj
  have final := X.Z.data.assigned k hk
  exact ⟨by omega,le_max' _ _ X.Z.occupied,by omega⟩

private theorem times :
    3 ≤ X.start ∧ X.start+2 ≤ X.special ∧ X.special ≤ X.finish ∧ X.finish ≤ 8*T ∧
    X.start ≤ X.Q.lowTime (X.Z.l+1) ∧ X.Q.lowTime (X.Z.l+1) ≤ X.finish := by
  have := X.ends
  have := X.order
  have := X.Q.lowTime_mem (X.Z.l+1)
  have := X.Q.lowTime_mem (X.Z.i+1)
  have := X.Q.lowTime_mem (X.last+1)
  unfold start special finish
  rcases (show X.Z.i ≤ X.last from X.order.2.1).eq_or_lt with e|e
  · rw [e]
    omega
  · omega

private theorem match_row (hj : j ∈ X.Z.V) :
    X.start + 1 ≤ X.assigned j ∧ X.assigned j ≤ X.finish ∧
    X.Q.row (X.assigned j) = X.P.lowRow j := by
  have h := X.Z.data.assigned j hj
  have bound : X.Z.site j ≤ X.last := le_max' _ _ (mem_image_of_mem _ hj)
  have := X.Q.lowTime_mem (X.last+1)
  have mem := h.2.2.2.2
  simp only [Path.pair, mem_insert, mem_singleton] at mem
  unfold start finish assigned
  split <;> exact ⟨by omega,by omega,by grind⟩

private theorem lower_time (hj : j ∈ X.Z.V) :
    T+4 ≤ X.P.lowTime j ∧ X.P.lowTime j ≤ 2*T ∧ 2*j+2 ≤ 2*T ∧ 2 ≤ j := by
  have := early_pair (mem_filter.mp (X.Z.data.lower hj)).1
  have := X.P.lowTime_mem j
  have := X.ht
  omega

private theorem attach_time :
    2*(X.Z.anchor-2)+4 ≤ X.attach ∧ X.attach ≤ 2*T ∧ 2*X.Z.anchor+2 ≤ 2*T ∧
    2 ≤ X.Z.anchor := by
  have := X.lower_time (j := X.Z.anchor) (atRank_mem _ _)
  have := X.P.lowTime_mem X.Z.anchor
  unfold attach
  omega

/-- If there are any return edges, the terminal case is impossible.
In the suffix case the two rises supply the product bound. -/
private theorem return_cap (hd : 0 < X.plan.d) : X.plan.ref + X.plan.top ≤ 2*X.plan.lift := by
  obtain ⟨j,hj,last⟩ := mem_image.mp X.last_mem
  rcases X.Z.chosen with term | ⟨E,c,big,_,base,rest⟩
  · have eq := le_antisymm (term X.last X.last_mem) X.order.2.1
    simp [plan,finish,special,eq] at hd
  · obtain ⟨u,hu,eq⟩ := mem_image.mp X.Z.occupied
    have h := (rest u hu).1
    have cap := X.Z.suffix_bounds big base (last ▸ (rest j hj).2 :
      20*rise X.g X.Z.l X.last ≤ 21*E)
    have le := X.inc'.monotone (show c+1 ≤ X.Z.i-1 by omega)
    change X.g (X.Z.l+1) + 3 + (X.g (X.last+1)+3) ≤ 2*(X.g (X.Z.i-1)-2)
    exact cap.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right le _))

private theorem few : X.Z.V.card ≤ 2*T := by
  have sub : X.Z.V ⊆ range (2*T) := by
    intro j hj
    have := X.lower_time hj
    exact mem_range.mpr (by omega)
  exact (card_le_card sub).trans (card_range _).le

set_option maxHeartbeats 1200000 in
private theorem code (i : Fin 24) : X.plan.values i < T^4 := by
  have ht := X.ht
  have depth := gridDepth_mul_le (by omega : 0 < T) n
  have small := W.A.size
  have depth' := Nat.le_mul_of_pos_left (gridDepth T n) (by omega : 0 < T)
  have hc (j) (hj : j ≤ X.Z.anchor) : X.h j ≤ gridDepth T n :=
    (X.inc.monotone hj).trans (X.P.floorBound W.reg (by omega) (by omega) X.attach_time.2.2.1)
  have ga (j) (hj : j ≤ X.Z.r) : X.g j ≤ gridDepth T n :=
    (X.inc'.monotone hj).trans (X.Q.floorBound W.reg (by omega) le_rfl
      (by have := X.ends; omega))
  have em : X.Z.early ≤ X.Z.middle := (atRank_strict _).monotone
    (Fin.le_def.mpr (by have := X.Z.Q.first; have := X.Z.Q.middle; omega))
  have ma : X.Z.middle ≤ X.Z.anchor := (atRank_strict _).monotone
    (Fin.le_def.mpr (by have := X.Z.Q.middle; have := X.Z.Q.last; omega))
  have hm := hc _ ma
  have he := hc _ (em.trans ma)
  have ha := hc _ le_rfl
  have hs := Nat.mul_le_mul_left T (hc (X.Z.middle-1) (by omega))
  have hy := Nat.mul_le_mul_left T hm
  have hu := Nat.mul_le_mul_left T he
  have ord := X.order
  have gl := ga (X.Z.l+1) (by omega)
  have gt := ga (X.last+1) (by omega)
  have gi := ga (X.Z.i-1) (by omega)
  have gc := ga (X.Z.i+1) (by omega)
  have hk : X.Z.k ≤ 101 + gridDepth T n :=
    Nat.add_le_add_left ((Nat.sub_le _ _).trans ha) _
  have hr : X.Z.ρ ≤ 301 + gridDepth T n := by
    have sc : siteCost X.g X.Z.i ≤ 101 + gridDepth T n :=
      Nat.add_le_add_left ((Nat.sub_le _ _).trans gc) _
    exact (Nat.add_le_add_left (max_le hk sc) 200).trans (by omega)
  have len := X.times
  have light := X.few
  have power : T ≤ T^3 := Nat.le_pow (by decide)
  have ample : 4096*T^3 ≤ T^4 := by
    rw [show T^4 = T*T^3 from Nat.pow_succ']
    exact Nat.mul_le_mul_right _ ht
  have low : X.Z.gainExp ≤ gridDepth T n :=
    (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans ha)
  have high : X.Z.highExp ≤ gridDepth T n :=
    (Nat.sub_le _ _).trans (ga _ (by omega))
  have size : T*X.Z.sizeExp = T*X.h X.Z.middle+T := Nat.mul_succ _ _
  have cutoff : T*(X.h X.Z.early+1) = T*X.h X.Z.early+T := Nat.mul_succ _ _
  fin_cases i <;> simp [Plan.values,plan] <;> omega

private theorem valid : X.plan.Valid T X.Z := by
  have := X.times
  have := X.match_row (j := X.Z.middle) (atRank_mem _ _)
  have := X.ht
  refine ⟨?_,?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,X.return_cap,
    (Nat.div_le_self _ _).trans X.few,X.code⟩
  · simp only [plan]; omega
  · simp only [plan]; omega
  · simp only [plan]; omega
  · have := X.match_row (j := X.Z.anchor) (atRank_mem _ _)
    simp only [plan]
    omega
  · simp only [plan]; omega
  · simp only [plan]; omega
  · exact Nat.add_le_add_right (X.inc'.monotone (show X.last+1 ≤ X.Z.r from X.order.2.2)) _

private theorem high_vertex {r : ℕ} (hr : X.Z.l ≤ r)
    (low : 2*r+3 ≤ t) (up : t ≤ 8*T) :
    T ≤ count (X.H'.tag t) ∧ T*(X.g r-2) ≤ gain (X.H'.tag t) ∧
      T*(X.g r-2) + T/10 ≤ count (X.H'.tag t) := by
  have large := X.gap (j := X.Z.anchor) (X.Z.data.lower (atRank_mem _ _)) X.Z.data.ends.1
  have b := X.inc'.monotone hr
  have base : 2 ≤ X.g X.Z.l := (by omega : 2 ≤ X.h X.Z.anchor + 6).trans large
  exact X.H'.lower le_rfl low up (base.trans b)

private theorem vertex_high (hi : i ≤ X.plan.len) : X.plan.Vertex T i (X.tag i) := by
  rw [tag,if_pos hi]
  change i ≤ X.finish - X.start at hi
  have ht := X.ht
  have times := X.times
  have range : X.start ≤ X.finish-i := by omega
  have order := X.order
  have ends := X.ends
  have upper : X.finish-i ≤ 8*T := by omega
  have bounds := X.high_vertex le_rfl range upper
  have ret (h : i ≤ X.plan.d) :
      T*(X.g (X.Z.i-1)-2) ≤ gain (X.H'.tag (X.finish-i)) ∧
      T*(X.g (X.Z.i-1)-2) + T/10 ≤ count (X.H'.tag (X.finish-i)) := by
    change i ≤ X.finish - X.special at h
    have special : 2*(X.Z.i+1)+1 ≤ X.special := (X.Q.lowTime_mem _).1
    exact (X.high_vertex (by omega : X.Z.l ≤ X.Z.i-1) (by omega) upper).2
  refine ⟨bounds.1,fun _ => bounds.2.1,fun _ => bounds.2.2,
    fun h => (Nat.not_lt.mpr hi h).elim,?_,?_,?_,fun h _ => (ret h).1,fun h _ => (ret h).2⟩
  · intro h
    change i = X.finish-X.start+1 at h
    omega
  · rintro rfl
    exact X.H'.upper le_rfl (by omega) (by omega : 2*(X.last+1)+2 ≤ 8*T)
  · intro _ h
    change i = X.finish - X.Q.lowTime (X.Z.l+1) at h
    rw [show X.finish-i = X.Q.lowTime (X.Z.l+1) by omega]
    exact X.H'.upper le_rfl (by omega) (by omega : 2*(X.Z.l+1)+2 ≤ 8*T)

private theorem vertex_anchor (hi : X.plan.len < i) (b : i < X.plan.len+3) :
    X.plan.Vertex T i (X.tag i) := by
  have ht := X.ht
  have tm := X.attach_time
  have big : 2 ≤ X.h (X.Z.anchor-2) := by
    have gap := (X.Z.anchor_bounds X.inc).2.1
    have huge := (X.Z.rho_bounds X.inc).1
    have span : X.Z.k = 101 + (X.h X.Z.anchor - X.h (X.Z.anchor-2)) := rfl
    have hs : X.Z.gainExp = X.h X.Z.anchor - X.Z.k - 3 := rfl
    have := (X.Z.rho_bounds X.inc).2.1
    omega
  have bound (t) (l : X.attach-1 ≤ t) (r : t ≤ X.attach) :
      T ≤ count (X.L.tag t) ∧ T*X.plan.low ≤ gain (X.L.tag t) := by
    have h := X.L.lower (by omega) (by omega : 2*(X.Z.anchor-2)+3 ≤ t) (by omega) big
    have loss : X.plan.low ≤ X.h (X.Z.anchor-2) - 2 := by
      change X.h X.Z.anchor - (101+(X.h X.Z.anchor-X.h (X.Z.anchor-2))) - 3 ≤ _
      omega
    exact ⟨h.1, (Nat.mul_le_mul_left T loss).trans h.2.1⟩
  have valid := X.valid
  have := valid.refPos
  have := valid.distinguished
  have := valid.suffix
  have pair : T ≤ count (X.tag i) ∧ T*X.plan.low ≤ gain (X.tag i) := by
    rw [tag,if_neg (Nat.not_le.mpr hi)]
    split <;> exact bound _ (by omega) (by omega)
  refine ⟨pair.1,fun h => (hi.not_ge h).elim,fun h => (hi.not_ge h).elim,fun _ => pair.2,
    ?_,fun h => by omega,fun _ h => by omega,fun h _ => by omega,fun h _ => by omega⟩
  intro h
  rw [tag,if_neg (Nat.not_le.mpr hi),if_pos h]
  exact X.L.upper (by omega) (by omega) tm.2.2.1

private theorem edge_high (pos : 0 < i) (hi : i ≤ X.plan.len) :
    X.plan.Edge T i (X.tag (X.plan.parent i)) (X.tag i) := by
  have times := X.times
  have ht := X.ht
  have order := X.order
  have ends := X.ends
  have range : i ≤ X.finish-X.start := hi
  have start : 3 ≤ X.start := times.1
  rw [Plan.parent,if_neg (by omega),tag,if_pos (by omega : i-1 ≤ X.plan.len),
    tag,if_pos hi]
  have eq : X.finish-i = X.finish-(i-1)-1 := by omega
  rw [eq]
  refine ⟨X.H'.adjacent (by omega) (by omega),fun _ => X.H'.before le_rfl (by omega)
    (by omega),?_,fun e => by omega⟩
  intro e
  change i = X.finish - X.special + 1 at e
  rw [show X.finish-(i-1) = X.special by omega]
  exact X.H'.loss le_rfl (by omega) (by omega : 2*(X.Z.i+1)+2 ≤ 8*T)
    (Nat.lt_succ_self _) (X.Z.rho_bounds X.inc).2.2.1

private theorem edge_attach :
    X.plan.Edge T (X.plan.len+1) (X.tag (X.plan.parent (X.plan.len+1))) (X.tag (X.plan.len+1)) := by
  have len := X.valid.attach
  have := X.valid.suffix
  have := X.valid.distinguished
  rw [Plan.parent,if_pos rfl,tag,if_pos len,tag,if_neg (by omega),if_pos rfl]
  refine ⟨?_,fun h => by omega,fun h => by omega,fun h => by omega⟩
  have time := X.times
  have low := X.match_row (j := X.Z.anchor) (atRank_mem _ _)
  have atime := X.attach_time
  rw [show X.finish-X.plan.a = X.assigned X.Z.anchor-1 by simp only [plan]; omega,
    X.H'.row _ (by omega) (by omega),X.L.row _ (by omega) (by omega)]
  have h := X.Q.step (X.assigned X.Z.anchor-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ X.assigned X.Z.anchor),low.2.2] at h
  exact Or.symm h

private theorem edge_anchor :
    X.plan.Edge T (X.plan.len+2) (X.tag (X.plan.parent (X.plan.len+2))) (X.tag (X.plan.len+2)) := by
  have tm := X.attach_time
  have := X.valid.distinguished
  have := X.valid.suffix
  have ht := X.ht
  rw [Plan.parent,if_neg (by omega),show X.plan.len+2-1=X.plan.len+1 by omega,
    tag,if_neg (by omega),if_pos rfl,tag,if_neg (by omega),if_neg (by omega)]
  refine ⟨X.L.adjacent (by omega) (by omega),fun h => by omega,fun h => by omega,fun _ => ?_⟩
  exact X.L.loss (by omega) (by omega) tm.2.2.1 (by omega : X.Z.anchor-2 < X.Z.anchor)
    (D := gridDepth T n) le_rfl

private theorem landing (hj : j ∈ X.Z.V) :
    X.finish-X.assigned j ≤ X.plan.len ∧
    layer (X.tag (X.finish-X.assigned j)) = X.P.lowRow j := by
  have tm := X.times
  obtain ⟨l,h,eq⟩ := X.match_row hj
  have inside : X.finish-X.assigned j ≤ X.plan.len := by
    change _ ≤ X.finish-X.start
    omega
  refine ⟨inside,?_⟩
  rw [tag,if_pos inside,show X.finish-(X.finish-X.assigned j) = X.assigned j by omega,
    X.H'.row _ (by omega) (by omega),eq]

private theorem trim_signs {s : GridGrowth.Stock} {c c' y y' : ℕ}
    (both : s.Signs c y) (hc : c' ≤ c) (hy : y ≤ y') : s.Signs c' y' := by
  intro side
  obtain ⟨x,z,ix,iz,h⟩ := both side
  let f := Fin.castLEEmb (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
  refine ⟨_,_,ix.comp f.injective,iz.comp f.injective,fun j => ?_⟩
  obtain ⟨a,b,c,d⟩ := h (f j)
  exact ⟨a,b,c,d.trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hy) _)⟩

private theorem signs :
    (G.restrictStock (layer (X.tag X.plan.v)+1)
      (W.R.panelInterval W.R.b)).Signs X.plan.signs X.plan.size := by
  let j := X.Z.middle
  let t := X.P.lowTime j
  have lands : layer (X.tag X.plan.v) = X.P.row t :=
    (X.landing (j := j) (atRank_mem _ _)).2
  have ht := X.ht
  obtain ⟨low,up,endpair,big⟩ := X.lower_time (j := j) (atRank_mem _ _)
  change T+4 ≤ t at low
  change t ≤ 2*T at up
  have tm : 2*j+1 ≤ t := (X.P.lowTime_mem _).1
  have inside := X.P.inside _ up
  have bound := X.P.floor_le_height (D := gridDepth T n) (by omega : 2*(j-1)+2 ≤ 2*T)
    (by omega : 2*(j-1)+1 ≤ t-1) (by omega)
  have eq := X.P.minimum (t-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at eq
  have down : T*X.h (j-1) ≤ W.A.mu (X.P.row t) t := bound.trans_eq eq
  have upper : W.A.u (X.P.row t) t ≤ T*(X.h j+1) :=
    (X.P.low_height_lt (D := gridDepth T n) (by omega) endpair).le
  have both := (W.B.offers (X.P.row t) t (by omega) (by omega) (by omega) (by omega)).2.2.2.2
  simp only [dyadic_half] at both
  rw [lands,← W.root]
  exact trim_signs (MarkedGrid.signs_of_swaps
    (by have := W.A.rows; omega : X.P.row t+1 < H) both) (Nat.sub_le_sub_right down 1) upper

private def firstQuarter : Finset ℕ := (Iic X.Z.Q.a).image (atRank X.Z.V)

private theorem first_mem (hj : j ∈ X.firstQuarter) : j ∈ X.Z.V ∧ j ≤ X.Z.early := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact ⟨atRank_mem _ _,(atRank_strict _).monotone (mem_Iic.mp hx)⟩

/-- Count each floor-height bin once, at the assigned visit on the
matching row. Distinct low pairs have distinct integer parts. -/
private def bins (i : ℕ) : Finset ℕ :=
  (X.firstQuarter.filter (fun j => X.finish-X.assigned j = i)).image X.h

private theorem many : X.plan.packets ≤ ((range (X.plan.len+3)).biUnion X.bins).card := by
  have sub : X.firstQuarter.image X.h ⊆ (range (X.plan.len+3)).biUnion X.bins := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    have span := (X.landing (X.first_mem hj).1).1
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega : X.finish-X.assigned j < X.plan.len+3),
      mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩,rfl⟩⟩
  apply le_trans _ (card_le_card sub)
  rw [card_image_of_injective _ X.inc.injective,firstQuarter,
    card_image_of_injective _ (atRank_strict _).injective,Fin.card_Iic]
  exact X.Z.Q.first.ge

private theorem packets (hj : j ∈ X.bins i) :
    ∃ u, u ≤ X.plan.cutoff ∧ u/T = j ∧
    G.PacketScale (fun _ : Unit => layer (X.tag i)+1)
      (fun _ => W.R.panelLo (layer (X.tag i))) (fun _ => W.R.panelHi (layer (X.tag i))) T () u := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  obtain ⟨f,rfl⟩ := mem_filter.mp hk
  obtain ⟨mem,before⟩ := X.first_mem f
  rw [(X.landing mem).2]
  have ht := X.ht
  have tm := X.lower_time mem
  have row := X.P.inside _ tm.2.1
  refine ⟨X.P.height (X.P.lowTime k),?_,?_,?_⟩
  · exact (X.P.low_height_lt (D := gridDepth T n) (by omega) tm.2.2.1).le.trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (X.inc.monotone before)))
  · rw [h,Path.floorHeight,if_pos tm.2.2.1]
  · exact W.packet_scale X.hq (by omega : X.P.row (X.P.lowTime k) < T^5)
      (by omega : X.P.lowTime k ≤ 10*T)

private theorem offer :
    G.Primary (layer (X.tag i)+1) (W.R.panelInterval W.R.b).left (W.R.panelInterval W.R.b).right
      (2^gain (X.tag i)) (2^count (X.tag i)) := by
  have tm := X.times
  have ta := X.attach_time
  have eq : X.plan.len = X.finish-X.start := rfl
  rw [tag]
  split
  · exact X.H'.offers _ (by omega) (by omega)
  · split <;> exact X.L.offers _ (by omega) (by omega)

private theorem edge (pos : 0 < i) (hi : i < X.plan.len+3) :
    X.plan.Edge T i (X.tag (X.plan.parent i)) (X.tag i) := by
  rcases (show i ≤ X.plan.len ∨ i = X.plan.len+1 ∨ i = X.plan.len+2 by omega) with h | rfl | rfl
  · exact X.edge_high pos h
  · exact X.edge_attach
  · exact X.edge_anchor

private def labels : ConfigLabels W where
  h := X.h
  high := X.g
  row := X.P.lowRow
  pair := X.Q.pair
  S := overlap X.P X.Q
  I := GridCommon.high T
  Z := X.Z
  inc := X.inc
  gap _ hj _ hi := X.gap hj hi
  P := X.plan
  valid := X.valid
  tag := X.tag
  vertex i hi := (le_or_gt i X.plan.len).elim X.vertex_high (fun h => X.vertex_anchor h hi)
  edge _ pos hi := X.edge pos hi
  offer _ _ := X.offer
  signs := X.signs
  bins := X.bins
  many := X.many
  packets _ _ _ hj := X.packets hj

end
end Trace

/-- A failed configuration exclusion yields the labels, unary supplies
and binary edge tests used in the high-path ordering argument. -/
theorem config_labels (W : Sample G T a) (ht : 4096 ≤ T) (hq : 2^(3000*T) ≤ q)
    (bad : ¬W.Config) : Nonempty (ConfigLabels W) := by
  unfold Config at bad
  push Not at bad
  obtain ⟨P,Q,M,gap,bad⟩ := bad
  have inc := P.floorStrict W.reg (by omega) (by omega)
  obtain ⟨Z⟩ := not_not.mp (mt (exclusions_of_no_config inc) bad)
  obtain ⟨L⟩ := W.labeled P (by omega)
  obtain ⟨H'⟩ := W.labeled Q le_rfl
  exact ⟨(Trace.mk ht hq P Q M gap L H' Z).labels⟩

end Sample
end BDR.Sharp
