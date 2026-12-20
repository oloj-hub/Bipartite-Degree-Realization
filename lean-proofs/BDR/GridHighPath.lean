import BDR.GridBands
import BDR.GridExchange
import BDR.GridPacketBounds
import BDR.GridRealize
import BDR.GridSigns

/-!
# Bounds on the high path and its anchor

Work in integer parts of base-b logarithms until the final conversion
to gains. The paper's loss parameters are b^k and b^ρ. The endpoint at
the third quartile is on the anchor, the second quartile gives sign
sequences, and the first quarter provides packet heights.
-/

namespace BDR.Sharp.Trajectory.HighConfig
open Finset

variable {h row high : ℕ → ℕ} {pair : ℕ → Finset ℕ} {S I : Finset ℕ}
  (Z : HighConfig h row high pair S I)

def early := atRank Z.V Z.Q.a
def middle := atRank Z.V Z.Q.b
def anchor := atRank Z.V Z.Q.c
def k := cost h Z.anchor
def ρ := 200 + max Z.k (siteCost high Z.i)
def diameterExp := h Z.early + 2
def sizeExp := h Z.middle + 1
def gainExp := h Z.anchor - Z.k - 3
def highExp := high Z.l - 2

private theorem spread (inc : StrictMono h) {V : Finset ℕ} (a b : Fin V.card)
    (ab : a ≤ b) : b.val - a.val ≤ h (atRank V b) - h (atRank V a) := by
  let F := (Icc a b).image (atRank V)
  have bounds (j) (hj : j ∈ F) : h (atRank V a) ≤ h j ∧ h j ≤ h (atRank V b) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    have mono := (inc.comp (atRank_strict V)).monotone
    exact ⟨mono ha,mono hb⟩
  have count := count_bound inc bounds
  unfold F at count
  rw [card_image_of_injective _ (atRank_strict V).injective, Fin.card_Icc] at count
  omega

theorem gap_lower (inc : StrictMono h) : Z.V.card ≤ 5*Z.Q.gap h := by
  have ha := Z.Q.first
  have hb := Z.Q.middle
  have hc := Z.Q.last
  have many := Z.data.cheap.1
  have ab := spread inc Z.Q.a Z.Q.b (Fin.le_def.mpr (by omega))
  have bc := spread inc Z.Q.b Z.Q.c (Fin.le_def.mpr (by omega))
  unfold Quartiles.gap
  omega

theorem rho_bounds (inc : StrictMono h) :
    101 ≤ Z.k ∧ Z.k ≤ Z.ρ ∧ siteCost high Z.i ≤ Z.ρ ∧ 100000*Z.ρ ≤ Z.Q.gap h := by
  have c := Z.cheap
  have g := Z.gap_lower inc
  have m := Z.data.cheap.1
  have hk : 1000000000000*Z.k ≤ Z.V.card := Z.data.cheap.2 _ (atRank_mem _ _)
  have lo : 101 ≤ Z.k := by unfold k cost; omega
  unfold ρ
  omega

/-- Bounds needed for the diameter, primary gain, correction lengths
and number of packet heights, all before reordering the visits. -/
theorem anchor_bounds (inc : StrictMono h) :
    Z.diameterExp ≤ Z.sizeExp ∧ 100*Z.ρ + Z.sizeExp ≤ Z.gainExp ∧
    1 + 40*Z.ρ + Z.diameterExp ≤ h (Z.middle-1) ∧ 10000*Z.k ≤ Z.V.card/4 := by
  obtain ⟨lo,hk,_,hg⟩ := Z.rho_bounds inc
  have cheap := Z.data.cheap.2
  have h₁ : 1000000000000*Z.k ≤ Z.V.card := cheap _ (atRank_mem _ _)
  have h₂ : 1000000000000*cost h Z.middle ≤ Z.V.card := cheap _ (atRank_mem _ _)
  have h₃ := inc.monotone (show Z.middle-2 ≤ Z.middle-1 by omega)
  have h₄ := Z.gap_lower inc
  change 100000*Z.ρ ≤ min (h Z.middle - h Z.early) (h Z.anchor - h Z.middle) at hg
  change Z.V.card ≤ 5*min (h Z.middle - h Z.early) (h Z.anchor - h Z.middle) at h₄
  unfold cost at h₂
  unfold diameterExp sizeExp gainExp
  omega

/-- Every high gain and supply exceeds the upper bound on the
anchor endpoint. Two such factors cover the terminal gain with
the loss margin required on the whole path. -/
theorem path_bounds (inc : StrictMono h)
    (gap : ∀ j ∈ S, ∀ i ∈ I, h j+6 ≤ high i) :
    h Z.anchor + 3 ≤ Z.highExp ∧ 3*Z.ρ + (high Z.r+3) ≤ 2*Z.highExp := by
  obtain ⟨lo,hk,_,hg⟩ := Z.rho_bounds inc
  have hw := Z.data.width
  have ht := gap Z.anchor (Z.data.lower (atRank_mem _ _)) Z.l Z.data.ends.1
  change 100000*Z.ρ ≤ min (h Z.middle - h Z.early) (h Z.anchor - h Z.middle) at hg
  unfold highExp
  omega

/-- In the suffix case both factors profit from the rise by E. -/
theorem suffix_bounds {E i₀ last : ℕ}
    (big : 10000 ≤ E) (base : E ≤ rise high Z.l i₀)
    (top : 20*rise high Z.l last ≤ 21*E) :
    (high (Z.l+1) + 3) + (high (last+1) + 3) ≤ 2*(high (i₀+1)-2) := by
  unfold rise at base top
  omega

variable {b : ℝ}

theorem numerical (inc : StrictMono h) (base : 2 ≤ b) :
    64 ≤ b^Z.k ∧ b^Z.k ≤ b^Z.ρ ∧ 1 ≤ b^Z.diameterExp ∧
    b^Z.diameterExp ≤ b^Z.sizeExp ∧ (b^Z.ρ)^100*b^Z.sizeExp ≤ b^Z.gainExp ∧
    (b^Z.ρ)^40*b^Z.diameterExp ≤ b^(h (Z.middle-1))/2 := by
  obtain ⟨lo,hk,_,_⟩ := Z.rho_bounds inc
  obtain ⟨diam,gain,sign,_⟩ := Z.anchor_bounds inc
  have one : 1 ≤ b := by linarith
  refine ⟨?_,pow_le_pow_right₀ one hk,one_le_pow₀ one,pow_le_pow_right₀ one diam,?_,?_⟩
  · exact le_trans (show (64 : ℝ) ≤ 2^6 by norm_num)
      ((pow_le_pow_left₀ (by norm_num) base 6).trans (pow_le_pow_right₀ one (by omega)))
  · rw [← pow_mul, ← pow_add, mul_comm Z.ρ]
    exact pow_le_pow_right₀ one gain
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have pos : 0 ≤ b := by linarith
    apply le_trans (mul_le_mul_of_nonneg_left base (by positivity))
    rw [← pow_mul, ← pow_add, ← pow_succ]
    exact pow_le_pow_right₀ one (by rw [mul_comm Z.ρ]; omega)

/-! ## Capacity checks after grouping the gains -/

noncomputable section

variable {U F : Type*} {L R : F → U} {p N : U → ℕ} {u v : U} {P B C : ℝ}

def cap (p N : U → ℕ) (u v : U) : ℝ :=
  min ((p u : ℝ)*p v) (min ((p u : ℝ)*N u) ((p v : ℝ)*N v))

/-- The count at a later visit is controlled by its predecessor.
For the suffix estimate, the predecessor of the first suffix vertex
supplies the count bound at that vertex. -/
theorem forward_cap (hB : 1 ≤ B)
    (cur : P ≤ p u) (prev : P ≤ B * N v) (supply : (p v : ℝ) ≤ B * N u) :
    P * p v ≤ B * cap p N u v := by
  have hb : 0 ≤ B := by linarith
  unfold cap
  rw [mul_min_of_nonneg _ _ hb,mul_min_of_nonneg _ _ hb]
  refine le_min ?_ (le_min ?_ ?_)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cur.trans (le_mul_of_one_le_left (by positivity) hB))
      (by positivity)
  · rw [mul_left_comm]
    exact mul_le_mul cur supply (by positivity) (by positivity)
  · rw [mul_left_comm,mul_comm P]
    exact mul_le_mul_of_nonneg_left prev (by positivity)

theorem cap_floor {M : ℝ} (pos : 0 ≤ M)
    (pu : M ≤ p u) (pv : M ≤ p v) (nu : M ≤ N u) (nv : M ≤ N v) :
    M^2 ≤ cap p N u v := by
  rw [sq]
  exact le_min (mul_le_mul pu pv pos (by positivity))
    (le_min (mul_le_mul pu nu pos (by positivity)) (mul_le_mul pv nv pos (by positivity)))

/-- The attachment edge goes from a high vertex u to the designated
anchor endpoint v. Only the count at v needs a loss factor. -/
theorem attach_cap (hB : 1 ≤ B) (low : P ≤ p v)
    (gain : p v ≤ p u) (count : p v ≤ N u) (supply : P ≤ B * N v) :
    P*p v ≤ B * cap p N u v := by
  have hb : 0 ≤ B := by linarith
  have le : P ≤ p u := low.trans (by exact_mod_cast gain)
  have up := le.trans (le_mul_of_one_le_left (by positivity) hB)
  unfold cap
  rw [mul_min_of_nonneg _ _ hb,mul_min_of_nonneg _ _ hb,← mul_assoc,← mul_assoc]
  refine le_min (mul_le_mul_of_nonneg_right up (by positivity)) (le_min ?_ ?_)
  · exact mul_le_mul up (by exact_mod_cast count) (by positivity) (by positivity)
  · rw [mul_left_comm,mul_comm P]
    exact mul_le_mul_of_nonneg_left supply (by positivity)

/-- A loss bound on the anchor gives its own off-path inequality. -/
theorem anchor_cap (hB : C ≤ B) (low : P ≤ p u)
    (loss : (p u : ℝ)*p v ≤ C * cap p N u v) :
    P * p v ≤ B * cap p N u v := by
  exact (mul_le_mul_of_nonneg_right low (by positivity)).trans
    (loss.trans (mul_le_mul_of_nonneg_right hB (by unfold cap; positivity)))

/-- On the high path, the minimum of the three products is still
large enough to pay for the last gain with the cubed loss margin. -/
theorem path_cap (inc : StrictMono h) (base : 2 ≤ b)
    (gap : ∀ j ∈ S, ∀ i ∈ I, h j+6 ≤ high i)
    (pu : b^Z.highExp ≤ p u) (pv : b^Z.highExp ≤ p v)
    (nu : b^Z.highExp ≤ N u) (nv : b^Z.highExp ≤ N v)
    {last : U} (endGain : (p last : ℝ) ≤ b^(high Z.r+3)) :
    (b^Z.ρ)^3 * p last ≤ cap p N u v := by
  have hb : 1 ≤ b := by linarith
  have pos : 0 ≤ b := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left endGain (by positivity))
  apply le_trans _ (cap_floor (by positivity) pu pv nu nv)
  rw [← pow_mul,← pow_add,← pow_mul,mul_comm Z.ρ,mul_comm Z.highExp]
  exact pow_le_pow_right₀ hb (Z.path_bounds inc gap).2

/-- A rise by E in the two factors suffices for the stronger product
bound on the return from the distinguished edge to the terminal. -/
theorem suffix_cap {E i₀ last : ℕ} {Q : ℝ} {root : U}
    (base : 2 ≤ b) (big : 10000 ≤ E) (start : E ≤ rise high Z.l i₀)
    (top : 20*rise high Z.l last ≤ 21*E)
    (q : Q ≤ b^(high (Z.l+1)+3)) (endGain : (p root : ℝ) ≤ b^(high (last+1)+3))
    (pu : b^(high (i₀+1)-2) ≤ p u) (pv : b^(high (i₀+1)-2) ≤ p v)
    (nu : b^(high (i₀+1)-2) ≤ N u) (nv : b^(high (i₀+1)-2) ≤ N v) :
    Q * p root ≤ cap p N u v := by
  have hb : 1 ≤ b := by linarith
  have pos : 0 ≤ b := by linarith
  apply le_trans (mul_le_mul q endGain (by positivity) (by positivity))
  apply le_trans _ (cap_floor (by positivity) pu pv nu nv)
  rw [← pow_add,← pow_mul,mul_comm _ 2]
  exact pow_le_pow_right₀ hb (Z.suffix_bounds big start top)

end

section Tree
variable {U F : Type*} [Fintype U] [Fintype F]
  {L R : F → U} {p N : U → ℕ} {d : F} {B P : ℝ} {root : U}

/-- The combinatorial part of the tree, independent of grouping.
The return edges are the edges after the distinguished one. -/
structure Orientation (L R : F → U) (d : F) (root : U) (levels : U → ℕ)
    (backEdges : Finset F) : Prop where
  adjacent : ∀ i, levels (L i)+1 = levels (R i) ∨ levels (R i)+1 = levels (L i)
  size : Fintype.card U ≤ Fintype.card F + 1
  forward : ∀ P : U → Prop, P root → (∀ i, P (L i) → P (R i)) → ∀ u, P u
  backward : ∀ P : U → ℕ → Prop, P (L d) 0 →
    (∀ i ∈ backEdges, ∀ j, P (R i) j → P (L i) (j+1)) →
    ∃ j ≤ Fintype.card F, P root j

def alternating (levels : U → ℕ) (u : U) : ℤ := if levels u % 2 = 0 then 1 else -1

omit [Fintype U] in
theorem alternating_sign (levels : U → ℕ) (u : U) :
    alternating levels u = 1 ∨ alternating levels u = -1 := by
  unfold alternating
  split <;> simp

noncomputable def capacity (L R : F → U) (p N : U → ℕ) (i : F) := cap p N (L i) (R i)

omit [Fintype U] in
/-- Convert degree at most three to the supply bound, including
both ends of each unoriented edge. -/
theorem supply_bounds [DecidableEq U]
    (degree : ∀ u, gridIncident L R (fun _ => 1) u ≤ 3) :
    GridSupplyBounds L R p N (capacity L R p N) := by
  refine ⟨degree,?_⟩
  intro i u hu
  rcases hu with rfl|rfl
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- Assemble the numeric and orientation tests for either the full
tree or its suffix. -/
noncomputable def setup {levels : U → ℕ} {backEdges : Finset F}
    (shape : Orientation L R d root levels backEdges)
    (hb : 64 ≤ B) (scale : B^100 ≤ P)
    (small : (Fintype.card F : ℝ) ≤ B)
    (maxGain : ∀ u, p u ≤ 2 ^ ⌈B⌉₊)
    (minGain : ∀ u, P ≤ p u)
    (edge : ∀ i, P * p (R i) ≤ B * capacity L R p N i)
    (loss : (p (L d) : ℝ) * p (R d) ≤ B * capacity L R p N d)
    (later : ∀ i ∈ backEdges, P * p root ≤ capacity L R p N i)
    : GridSetup L R p (capacity L R p N) B P d (alternating levels) := by
  have pos : 0 < B := by linarith
  have hp : 0 < P := lt_of_lt_of_le (by positivity) scale
  have gain (u) : 0 < p u := by exact_mod_cast hp.trans_le (minGain u)
  refine {
    root := root
    big := hb
    pos := hp
    gain := gain
    cap := edge
    loss := loss
    forward := shape.forward
    back := ?_
    sg := alternating_sign levels
    opp := ?_
    ha := scale
    hcap := ?_
    hf := small
    hu := shape.size
    hmax := maxGain
  }
  · intro Q start step
    obtain ⟨j,hj,hit⟩ := shape.backward Q start (fun i hi j => step i j (later i hi))
    exact ⟨j,le_trans (by exact_mod_cast hj) small,hit⟩
  · intro i
    have := shape.adjacent i
    unfold alternating
    split_ifs <;> omega
  · intro i
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (minGain _) hp.le).trans (edge i)

end Tree

section Corrections
variable {T n H q : ℕ} {G : MarkedGrid n H q} {U : Type*} [Fintype U]
    {levels lo hi : U → ℕ}

/-- Test for the two sign sequences, in the binary units of the
stocks. Losing a factor of two costs one binary digit. -/
theorem sequences_length (inc : StrictMono h) (ht : 1 ≤ T) :
    (((2:ℝ)^T)^Z.ρ)^40*((2:ℝ)^T)^Z.diameterExp ≤ (2:ℝ)^(T*h (Z.middle-1)-1) := by
  have slack := Nat.mul_le_mul_left T (Z.anchor_bounds inc).2.2.1
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm T 40] at slack
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  rw [Nat.mul_comm _ 40,Nat.mul_left_comm T 40]
  omega

/-- The retained integer parts of the early packet heights suffice
for the additional family of corrections, even if the ordering step
has moved the witnesses to other vertices. -/
theorem packet_differences (inc : StrictMono h) (ht : 200 ≤ T)
    (A : Finset ℕ) (many : Z.V.card/4 ≤ 4*A.card) (few : A.card ≤ 2*T)
    (bins : ∀ j ∈ A, ∃ w u, u ≤ T*(h Z.early+1) ∧ u/T = j ∧
      G.PacketScale levels lo hi T w u) :
    GridDifferences (alternating levels) (((2:ℝ)^T)^Z.k)
      (((2:ℝ)^T)^Z.diameterExp) (((2:ℝ)^T)^Z.sizeExp) (Available G levels lo hi) := by
  have hk := (Z.rho_bounds inc).1
  have hp := (Z.anchor_bounds inc).2.2.2
  have base : (2:ℝ) ≤ 2^T := by
    exact le_trans (by norm_num : (2:ℝ) ≤ 2^1) (pow_le_pow_right₀ (by norm_num) (by omega))
  apply MarkedGrid.differences_of_packet_bins (ρ := Z.k) (Z := T*(h Z.early+1)) (A := A)
    ht (by omega) (by omega) few (by positivity) le_rfl _ (Z.numerical inc base).2.2.2.1
    (alternating_sign levels) bins
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  unfold diameterExp
  ring_nf
  exact le_rfl

end Corrections

noncomputable section Realization

/-- Base and two losses after the choices are grouped. -/
def radix (T : ℕ) := (2:ℝ)^T
def allowance (T : ℕ) := radix T ^ Z.ρ
def anchorLoss (T : ℕ) := radix T ^ Z.k

variable {T n H q : ℕ} {G : MarkedGrid n H q}
    {U F U' F' : Type} [Fintype U] [Fintype F] [Fintype U'] [Fintype F']
    [DecidableEq U]

/-- Tests on grouped gains and counts at a high-path edge, oriented
from its later endpoint u towards the earlier endpoint v. -/
structure HighEdge (Z : HighConfig h row high pair S I) (T : ℕ)
    (p N : U → ℕ) (u v : U) : Prop where
  gainLeft : radix T ^ Z.highExp ≤ p u
  gainRight : radix T ^ Z.highExp ≤ p v
  countLeft : radix T ^ Z.highExp ≤ N u
  countRight : radix T ^ Z.highExp ≤ N v
  previous : (p v : ℝ) ≤ radix T ^ 2 * N u

/-- The additional tests on a return edge in the suffix case. The
terminal case has no such edges. -/
def ReturnEdge (Z : HighConfig h row high pair S I) (T : ℕ)
    (p N : U → ℕ) (w root u v : U) : Prop :=
  ∃ E i₀ last, 10000 ≤ E ∧ E ≤ rise high Z.l i₀ ∧ 20*rise high Z.l last ≤ 21*E ∧
    (p w : ℝ) ≤ radix T^(high (Z.l+1)+3) ∧ (p root : ℝ) ≤ radix T^(high (last+1)+3) ∧
    radix T^(high (i₀+1)-2) ≤ p u ∧ radix T^(high (i₀+1)-2) ≤ p v ∧
    radix T^(high (i₀+1)-2) ≤ N u ∧ radix T^(high (i₀+1)-2) ≤ N v

/-- The ordered visits and their grouped offers. The anchor is j.
The distinguished high-path edge is d. The vertices o and w attain
the minimum on the tree and on the high path, respectively. -/
structure Placement (Z : HighConfig h row high pair S I) (T : ℕ)
    (G : MarkedGrid n H q) (U F U' F' : Type)
    [Fintype U] [Fintype F] [Fintype U'] [Fintype F'] [DecidableEq U] where
  visit : U → GridVisit
  lo : U → ℕ
  hi : U → ℕ
  p : U → ℕ
  N : U → ℕ
  L : F → U
  R : F → U
  L' : F' → U'
  R' : F' → U'
  p' : U' → ℕ
  N' : U' → ℕ
  levels' : U' → ℕ
  j : F
  d : F
  d' : F'
  root : U
  root' : U'
  o : U
  w : U
  v : U'
  path : Finset F
  afterD : Finset F
  afterD' : Finset F'
  shape : Orientation L R d root (fun u => (visit u).row) afterD
  shape' : Orientation L' R' d' root' levels' afterD'
  suffix : GridSuffix L R p (capacity L R p N) d (alternating (fun u => (visit u).row))
    L' R' p' (capacity L' R' p' N') d' (alternating levels')
  rootEq : suffix.vertex root' = root
  onPath : ∀ i, suffix.edge i ∈ path
  onReturn : ∀ i ∈ afterD', suffix.edge i ∈ afterD
  frame : ∀ u, Frame G (visit u) (lo u) (hi u) (p u) (N u)
  sep : ∀ u v, u ≠ v → (visit u).Separated (visit v)
  edges : ∀ i, (visit (L i)).Edge (visit (R i)) ∨ (visit (R i)).Edge (visit (L i))
  degree : ∀ u, gridIncident L R (fun _ => 1) u ≤ 3
  size : (Fintype.card F : ℝ) ≤ Z.allowance T
  upper : ∀ u, p u ≤ 2^⌈Z.allowance T⌉₊
  minimum : ∀ u, p o ≤ p u
  low : o = L j ∨ o = R j
  anchorLarge : radix T ^ Z.gainExp ≤ p o
  anchorSmall : (p o : ℝ) ≤ radix T ^ (h Z.anchor+3)
  pathMin : ∀ i ∈ path, p w ≤ p (L i) ∧ p w ≤ p (R i)
  rootMin : p w ≤ p root
  suffixMin : ∀ u, p w ≤ p' u
  pathTest : ∀ i ∈ path, HighEdge Z T p N (L i) (R i)
  predecessor : ∀ i, (p w : ℝ) ≤ radix T ^ 2 * N (R (suffix.edge i))
  terminal : (p root : ℝ) ≤ radix T ^ (high Z.r+3)
  returning : ∀ i ∈ afterD, (p w : ℝ) * p root ≤ capacity L R p N i
  anchorTest : (p (L j) : ℝ) * p (R j) ≤ Z.anchorLoss T * capacity L R p N j
  special : (p (L d) : ℝ) * p (R d) ≤ Z.allowance T * capacity L R p N d
  attach : ∀ i, i ∉ path → i ≠ j →
    R i = L j ∧ p (R i) ≤ p (L i) ∧ p (R i) ≤ N (L i)
  reachRoot : GridReach L R path root w
  reachSign : GridReach L R path (suffix.vertex v) w
  panel : ColInterval
  signLeft : lo (suffix.vertex v) ≤ G.mark (visit (suffix.vertex v)).row panel.left
  signRight : G.mark (visit (suffix.vertex v)).row panel.right ≤ hi (suffix.vertex v)
  signs : (G.restrictStock (visit (suffix.vertex v)).row panel).Signs (T*h (Z.middle-1)-1)
    (T*Z.sizeExp)
  bins : Finset ℕ
  many : Z.V.card/4 ≤ 4*bins.card
  few : bins.card ≤ 2*T
  packets : ∀ j ∈ bins, ∃ w u, u ≤ T*(h Z.early+1) ∧ u/T = j ∧
    G.PacketScale (fun u => (visit u).row) lo hi T w u

namespace Placement
variable {Z : HighConfig h row high pair S I} (W : Placement Z T G U F U' F')
  (inc : StrictMono h) (ht : 200 ≤ T) (gap : ∀ j ∈ S, ∀ i ∈ I, h j+6 ≤ high i)

private theorem base (ht : 200 ≤ T) : 2 ≤ radix T :=
  (by norm_num : (2:ℝ) ≤ 2^1).trans (pow_le_pow_right₀ (by norm_num) (by omega))

include inc ht in
private theorem big : 64 ≤ Z.allowance T :=
  (Z.numerical inc (base ht)).1.trans (Z.numerical inc (base ht)).2.1

include inc ht in
private theorem sq_base : radix T ^ 2 ≤ Z.allowance T := by
  have := Z.rho_bounds inc
  exact pow_le_pow_right₀ (by linarith [base ht]) (by omega)

include inc ht in
private theorem min_bound :
    Z.allowance T ^ 100 * (radix T ^ Z.sizeExp) ≤ W.p W.o :=
  (Z.numerical inc (base ht)).2.2.2.2.1.trans W.anchorLarge

include inc ht in
private theorem min_power : Z.allowance T ^ 100 ≤ W.p W.o := by
  have hx : 1 ≤ radix T ^ Z.sizeExp := one_le_pow₀ (by linarith [base ht])
  exact (le_mul_of_one_le_right (by positivity) hx).trans (W.min_bound inc ht)

include inc ht gap in
private theorem edge_cap (i) :
    (W.p W.o : ℝ) * W.p (W.R i) ≤ Z.allowance T * capacity W.L W.R W.p W.N i := by
  have hB : 1 ≤ Z.allowance T := le_trans (by norm_num) (big (Z := Z) inc ht)
  have minGain (u) : (W.p W.o : ℝ) ≤ W.p u := by exact_mod_cast W.minimum u
  by_cases hi : i ∈ W.path
  · have e := W.pathTest i hi
    have le := W.anchorSmall.trans
      (pow_le_pow_right₀ (by linarith [base ht]) (Z.path_bounds inc gap).1)
    exact forward_cap hB (minGain _)
      ((le.trans e.countRight).trans (le_mul_of_one_le_left (by positivity) hB))
      (e.previous.trans (mul_le_mul_of_nonneg_right (sq_base inc ht) (by positivity)))
  have ca : Z.anchorLoss T ≤ Z.allowance T := (Z.numerical inc (base ht)).2.1
  by_cases hj : i = W.j
  · subst i
    exact anchor_cap ca (minGain _) W.anchorTest
  obtain ⟨same,large,count⟩ := W.attach i hi hj
  refine attach_cap hB (minGain _) large count ?_
  rw [same]
  have pos : 0 < (W.p (W.L W.j) : ℝ) :=
    (lt_of_lt_of_le (by have h := big (Z := Z) inc ht; positivity)
      (W.min_power inc ht)).trans_le (minGain _)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_left_comm (W.p (W.L W.j) : ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_left (minGain (W.R W.j)) pos.le)
  exact W.anchorTest.trans (mul_le_mul ca ((min_le_right _ _).trans (min_le_left _ _))
    (by unfold capacity cap; positivity) (by linarith))

include inc ht in
private theorem suffix_cap (i) :
    (W.p W.w : ℝ) * W.p' (W.R' i) ≤ Z.allowance T * capacity W.L' W.R' W.p' W.N' i := by
  have hB : 1 ≤ Z.allowance T := le_trans (by norm_num) (big (Z := Z) inc ht)
  have e := W.pathTest _ (W.onPath i)
  have test := W.pathMin _ (W.onPath i)
  have pow := sq_base (Z := Z) inc ht
  rw [W.suffix.gain,W.suffix.right,W.suffix.cap]
  exact forward_cap hB (by exact_mod_cast test.1)
    ((W.predecessor i).trans (mul_le_mul_of_nonneg_right pow (by positivity)))
    (e.previous.trans (mul_le_mul_of_nonneg_right pow (by positivity)))

private def full : GridSetup W.L W.R W.p (capacity W.L W.R W.p W.N)
    (Z.allowance T) (W.p W.o) W.d (alternating fun u => (W.visit u).row) :=
  setup W.shape (big inc ht) (W.min_power inc ht) W.size W.upper
    (fun u => by exact_mod_cast W.minimum u)
    (W.edge_cap inc ht gap) W.special (fun i hi =>
      (mul_le_mul_of_nonneg_right (by exact_mod_cast W.minimum W.w :
        (W.p W.o : ℝ) ≤ W.p W.w) (by positivity)).trans (W.returning i hi))

private def tailSetup : GridSetup W.L' W.R' W.p' (capacity W.L' W.R' W.p' W.N')
    (Z.allowance T) (W.p W.w) W.d' (alternating W.levels') := by
  refine setup W.shape' (big inc ht) ((W.min_power inc ht).trans (by exact_mod_cast W.minimum W.w))
    ?_ ?_ (fun u => by exact_mod_cast W.suffixMin u) (W.suffix_cap inc ht) ?_ ?_
  · exact le_trans (by exact_mod_cast Fintype.card_le_of_embedding W.suffix.edge) W.size
  · intro u
    rw [W.suffix.gain]
    exact W.upper _
  · rw [W.suffix.gain,W.suffix.gain,W.suffix.left,W.suffix.right,W.suffix.cap,W.suffix.dist]
    exact W.special
  · intro i hi
    rw [W.suffix.gain,W.rootEq,W.suffix.cap]
    exact W.returning _ (W.onReturn i hi)

include inc ht gap in
private theorem path_large (i) (hi : i ∈ W.path) :
    Z.allowance T ^ 3 * W.p W.root ≤ capacity W.L W.R W.p W.N i := by
  have e := W.pathTest i hi
  exact Z.path_cap inc (base ht) gap e.gainLeft e.gainRight e.countLeft e.countRight W.terminal

/-- The common exchange problem supplied by an ordered high path.
All capacity tests are derived from the grouped offers and their
predecessors. The sign sequences live at a single suffix vertex. -/
def problem : GridProblem W.suffix W.N (Z.allowance T) (Z.anchorLoss T)
    (W.p W.o) (W.p W.w) (radix T^Z.diameterExp) (radix T^Z.sizeExp)
    W.o W.v (Available G (fun u => (W.visit u).row) W.lo W.hi) := by
  obtain ⟨hc,hcb,hd,hdx,_,_⟩ := Z.numerical inc (base ht)
  refine {
    full := W.full inc ht gap
    suffix := W.tailSetup inc ht
    supply := supply_bounds W.degree
    hC := hc
    hCB := hcb
    hD := hd
    hDX := hdx
    hP := W.min_bound inc ht
    hPQ := by exact_mod_cast W.minimum W.w
    j := W.j
    ho := W.low
    hpo := rfl
    loss := W.anchorTest
    w := W.w
    hw := rfl
    hroot := ?_
    path := W.path
    cap := W.path_large inc ht gap
    root_reach := W.reachRoot
    vertex_reach := W.reachSign
    zero := available_zero _ _ _ _
    cost := ?_
    sequences := ?_
  }
  · change (W.p W.w : ℝ) ≤ W.p W.root
    exact_mod_cast W.rootMin
  · intro e b ok u
    obtain ⟨A,ha⟩ := ok u
    have c := ha.suffix_bound 0
    rw [ha.gain_eq,A.profile_zero,sub_zero] at c
    exact c
  · have hr := (W.frame (W.suffix.vertex W.v)).interior.2.1
    apply MarkedGrid.sequences (row := fun u => (W.visit u).row)
      (v := W.suffix.vertex W.v) (lo := W.lo) (hi := W.hi)
      (alternating_sign _ _) (by omega) rfl W.signLeft W.signRight
      W.signs (Z.sequences_length inc (by omega))
    rw [pow_mul]
    exact le_rfl

include inc ht gap W in
/-- An ordered placement of either high configuration yields a
balanced exchange on the original marked grid. -/
theorem exchange : G.HasExchange := by
  have diffs := Z.packet_differences inc ht W.bins W.many W.few W.packets
  obtain ⟨e,b,ok,trade⟩ := (W.problem inc ht gap).exchange diffs
  exact realize_trade W.visit W.frame W.sep W.edges
    (le_trans (by norm_num) (big (Z := Z) inc ht)) ok trade

end Placement

end Realization

section
variable {T n H q : ℕ} {G : MarkedGrid n H q}

/-- The placement premise asks for grouped offers, packet and sign
tests in separated windows. The integer exchange is derived above. -/
def Placeable (Z : HighConfig h row high pair S I) (T : ℕ) (G : MarkedGrid n H q) : Prop :=
  ∃ (U F U' F' : Type) (_ : Fintype U) (_ : Fintype F) (_ : Fintype U') (_ : Fintype F')
    (_ : DecidableEq U), Nonempty (Z.Placement T G U F U' F')

theorem exclusions (inc : StrictMono h) (ht : 200 ≤ T)
    (gap : ∀ j ∈ S, ∀ i ∈ I, h j+6 ≤ high i) (no : ¬G.HasExchange)
    (place : ∀ C : HighConfig h row high pair S I, C.Placeable T G) :
    Exclusions h row high pair S I := by
  apply exclusions_of_no_config inc
  rintro ⟨C⟩
  obtain ⟨U,F,U',F',t₁,t₂,t₃,t₄,t₅,⟨W⟩⟩ := place C
  exact no (W.exchange inc ht gap)

end

end BDR.Sharp.Trajectory.HighConfig
