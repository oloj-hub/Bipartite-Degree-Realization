import BDR.GridHighPath
import BDR.GridSample
import Mathlib.Data.Fin.VecNotation

/-! The labels and vertices used in the two high path tests. -/

namespace BDR.Sharp.Trajectory.HighConfig
open Finset

variable {n H q T a : ℕ} {G : MarkedGrid n H q}
    {h row high : ℕ → ℕ} {pair : ℕ → Finset ℕ} {S I : Finset ℕ}

abbrev Tag (T : ℕ) := Fin (T^5) × Fin (T^3+2) × Fin (T^3+2)
def layer (x : Tag T) := x.1.val
def gain (x : Tag T) := x.2.1.val
def count (x : Tag T) := x.2.2.val

/-- Number the high path backwards from the terminal, 0 through len.
The remaining vertices form the anchor. Attachment is to vertex a.
The suffix is 0 through s. Edge d is distinguished. -/
structure Plan where
  len : ℕ
  s : ℕ
  d : ℕ
  a : ℕ
  v : ℕ
  qpos : ℕ
  ref : ℕ
  top : ℕ
  lift : ℕ
  high : ℕ
  low : ℕ
  anchor : ℕ
  k : ℕ
  rho : ℕ
  signs : ℕ
  size : ℕ
  packets : ℕ
  cutoff : ℕ

namespace Plan
variable (P : Plan)

def parent (i : ℕ) := if i = P.len+1 then P.a else i-1

def values : Fin 24 → ℕ :=
  ![P.len,P.s,P.d,P.a,P.v,P.qpos,P.ref,P.top,P.lift,P.high,P.low,P.anchor,P.k,P.rho,P.signs,P.size,P.packets,P.cutoff,0,0,0,0,0,0]

end Plan

namespace Plan
variable (P : Plan)
structure Valid (T : ℕ) (Z : HighConfig h row high pair S I) : Prop where
  length : P.len+3 ≤ 10*T+1
  suffix : P.s < P.len
  distinguished : P.d < P.s
  attach : P.a ≤ P.len
  sign : P.v ≤ P.s
  refPos : P.qpos ≤ P.len
  hHigh : P.high = Z.highExp
  hLow : P.low = Z.gainExp
  hAnchor : P.anchor = h Z.anchor+3
  hK : P.k = Z.k
  hRho : P.rho = Z.ρ
  hSigns : P.signs = T*h (Z.middle-1)-1
  hSize : P.size = T*Z.sizeExp
  hPackets : P.packets = Z.V.card/4
  hCutoff : P.cutoff = T*(h Z.early+1)
  hTop : P.top ≤ high Z.r + 3
  returnCap : 0 < P.d → P.ref + P.top ≤ 2*P.lift
  few : P.packets ≤ 2*T
  code : ∀ i, P.values i < T^4

def Loss (T e : ℕ) (x y : Tag T) : Prop :=
  gain x + 2*(T/10) ≤ T*e + count y ∧ gain y + 2*(T/10) ≤ T*e + count x

structure Vertex (T i : ℕ) (x : Tag T) : Prop where
  raw : T ≤ count x
  highGain : i ≤ P.len → T*P.high ≤ gain x
  highCount : i ≤ P.len → T*P.high + T/10 ≤ count x
  anchorGain : P.len < i → T*P.low ≤ gain x
  anchorBound : i = P.len+1 → gain x + T/10 ≤ T*P.anchor
  endBound : i = 0 → gain x + T/10 ≤ T*P.top
  refBound : 0 < P.d → i = P.qpos → gain x + T/10 ≤ T*P.ref
  returnGain : i ≤ P.d → 0 < P.d → T*P.lift ≤ gain x
  returnCount : i ≤ P.d → 0 < P.d → T*P.lift + T/10 ≤ count x

structure Edge (T i : ℕ) (x y : Tag T) : Prop where
  adjacent : layer x+1 = layer y ∨ layer y+1 = layer x
  prev : i ≤ P.len → gain y + 2*(T/10) ≤ 2*T + count x
  special : i = P.d+1 → Loss T P.rho x y
  anchorLoss : i = P.len+2 → Loss T P.k x y

end Plan

structure ConfigLabels (W : Sample G T a) where
  h : ℕ → ℕ
  row : ℕ → ℕ
  high : ℕ → ℕ
  pair : ℕ → Finset ℕ
  S : Finset ℕ
  I : Finset ℕ
  Z : HighConfig h row high pair S I
  inc : StrictMono h
  gap : ∀ j ∈ S, ∀ i ∈ I, h j+6 ≤ high i
  P : Plan
  valid : P.Valid T Z
  tag : ℕ → Tag T
  vertex : ∀ i, i < P.len+3 → P.Vertex T i (tag i)
  edge : ∀ i, 0 < i → i < P.len+3 → P.Edge T i (tag (P.parent i)) (tag i)
  offer : ∀ i, i < P.len+3 →
    G.Primary (layer (tag i)+1) (W.R.panelInterval W.R.b).left (W.R.panelInterval W.R.b).right
      (2^gain (tag i)) (2^count (tag i))
  signs : (G.restrictStock (layer (tag P.v)+1) (W.R.panelInterval W.R.b)).Signs P.signs P.size
  bins : ℕ → Finset ℕ
  many : P.packets ≤ ((range (P.len+3)).biUnion bins).card
  packets : ∀ i, i < P.len+3 → ∀ j ∈ bins i, ∃ u, u ≤ P.cutoff ∧ u/T = j ∧
    G.PacketScale (fun _ : Unit => layer (tag i)+1)
      (fun _ => W.R.panelLo (layer (tag i))) (fun _ => W.R.panelHi (layer (tag i))) T () u

structure Grouped (T p N : ℕ) (x : Tag T) : Prop where
  gainLo : 2^gain x ≤ p
  gainHi : p ≤ 2^(T/10) * 2^gain x
  countLo : 2^count x ≤ 2^(T/10) * N

structure Ordered (Z : HighConfig h row high pair S I) (P : Plan) (T : ℕ)
    (G : MarkedGrid n H q) where
  valid : P.Valid T Z
  inc : StrictMono h
  gap : ∀ j ∈ S, ∀ i ∈ I, h j+6 ≤ high i
  tag : ℕ → Tag T
  p : ℕ → ℕ
  N : ℕ → ℕ
  visit : ℕ → GridVisit
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  layerEq : ∀ i, i < P.len+3 → (visit i).row = layer (tag i)+1
  frame : ∀ i, i < P.len+3 → Frame G (visit i) (lo i) (hi i) (p i) (N i)
  grouped : ∀ i, i < P.len+3 → Grouped T (p i) (N i) (tag i)
  sep : ∀ i j, i < P.len+3 → j < P.len+3 → i ≠ j → (visit i).Separated (visit j)
  edges : ∀ i, 0 < i → i < P.len+3 → (visit (P.parent i)).Edge (visit i) ∨
    (visit i).Edge (visit (P.parent i))
  vertex : ∀ i, i < P.len+3 → P.Vertex T i (tag i)
  edge : ∀ i, 0 < i → i < P.len+3 → P.Edge T i (tag (P.parent i)) (tag i)
  panel : ColInterval
  signLeft : lo P.v ≤ G.mark (visit P.v).row panel.left
  signRight : G.mark (visit P.v).row panel.right ≤ hi P.v
  signs : (G.restrictStock (visit P.v).row panel).Signs P.signs P.size
  bins : Finset ℕ
  many : P.packets ≤ 4*bins.card
  few : bins.card ≤ 2*T
  packets : ∀ j ∈ bins, ∃ i u, i < P.len+3 ∧ u ≤ P.cutoff ∧ u/T = j ∧
    G.PacketScale (fun i => (visit i).row) lo hi T i u

/-- The numeric tests for the two paths after grouping. -/
structure Estimates {Z : HighConfig h row high pair S I} {P : Plan} (W : Ordered Z P T G) :
    Prop where
  size : ((P.len+2 : ℕ) : ℝ) ≤ Z.allowance T
  upper : ∀ i, i < P.len+3 → W.p i ≤ 2^⌈Z.allowance T⌉₊
  lower : ∀ i, i < P.len+3 → radix T^Z.gainExp ≤ W.p i
  pathTest : ∀ i, i < P.len → HighEdge Z T W.p W.N i (i+1)
  anchorSmall : (W.p (P.len+1) : ℝ) ≤ radix T^(h Z.anchor+3)
  terminal : (W.p 0 : ℝ) ≤ radix T^(high Z.r+3)
  anchorLoss : (W.p (P.len+1) : ℝ)*W.p (P.len+2) ≤
    Z.anchorLoss T * cap W.p W.N (P.len+1) (P.len+2)
  loss : (W.p P.d : ℝ)*W.p (P.d+1) ≤ Z.allowance T * cap W.p W.N P.d (P.d+1)
  attach : W.p (P.len+1) ≤ W.p P.a ∧ W.p (P.len+1) ≤ W.N P.a
  large : ∀ i, i ≤ P.len → W.p (P.len+1) ≤ W.p i
  returnCap : ∀ i w, i < P.d → W.p w ≤ W.p P.qpos →
    (W.p w : ℝ) * W.p 0 ≤ cap W.p W.N i (i+1)

end BDR.Sharp.Trajectory.HighConfig
