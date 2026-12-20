import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Marked grids and balanced exchanges

Rows and columns start at zero. Marks and window endpoints are inclusive.
A token is identified by a natural number within a row. Two tokens may
therefore have the same position. All functions outside the indicated
finite index ranges are immaterial.
-/

open Finset
namespace BDR.Sharp

/-- The active indices specify consecutively ordered pairs. The two
positions in any pair are distinct, in either order. The index bound
is existential, so there is no restriction on the size of a packet. -/
def GridPacket (pos : ℕ → ℕ) (up down : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∃ (m : ℕ) (t : Finset (Fin m)) (x y : Fin m → ℕ), t.Nonempty ∧
    (∀ i ∈ t, x i ∈ up ∧ y i ∈ down ∧ pos (x i) ≠ pos (y i) ∧
      lo < min (pos (x i)) (pos (y i)) ∧ max (pos (x i)) (pos (y i)) < hi) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      max (pos (x i)) (pos (y i)) < min (pos (x j)) (pos (y j))) ∧
    ∑ i ∈ t, pos (x i) = ∑ i ∈ t, pos (y i)

/-- The supply bounds count tokens in an enlarged closed interval.
The distances on the opposite row omit the extra unit for endpoints. -/
structure MarkedGrid (n H q : ℕ) where
  mark : ℕ → ℕ → ℕ
  up : ℕ → Finset ℕ
  down : ℕ → Finset ℕ
  pos : ℕ → ℕ → ℕ
  strict : ∀ i a b, i < H → a < b → b < q → mark i a < mark i b
  mark_le : ∀ i a, i < H → a < q → mark i a ≤ n
  disjoint : ∀ i, i < H → Disjoint (up i) (down i)
  card_le : ∀ i, i < H → (up i ∪ down i).card ≤ n
  pos_le : ∀ i v, i < H → v ∈ up i ∪ down i → pos i v ≤ n
  supply : ∀ i a b, i+1 < H → 0 < a → a < b → b+1 < q →
    mark (i+1) b - mark (i+1) a ≤
      ((down i).filter (fun v => mark i (a-1) ≤ pos i v ∧ pos i v ≤ mark i (b+1))).card ∧
    mark i b - mark i a ≤
      ((up (i+1)).filter (fun v =>
        mark (i+1) (a-1) ≤ pos (i+1) v ∧ pos (i+1) v ≤ mark (i+1) (b+1))).card
  localBalance : ∀ i j, i < H → j+1 < q →
    GridPacket (pos i) (up i) (down i) (mark i j) (mark i (j+1))

/-- One closed window, specified by column indices. -/
structure GridVisit where
  row : ℕ
  left : ℕ
  right : ℕ
  deriving DecidableEq

def GridVisit.Interior (w : GridVisit) (H q : ℕ) : Prop :=
  0 < w.row ∧ w.row+1 < H ∧ 0 < w.left ∧ w.left ≤ w.right ∧ w.right+1 < q

def GridVisit.Separated (w v : GridVisit) : Prop :=
  w.row = v.row → w.right < v.left ∨ v.right < w.left

/-- Edges are oriented downwards. The lower visit has to come first
in column order, with one unused column separating the visits. -/
def GridVisit.Edge (w v : GridVisit) : Prop :=
  w.row+1 = v.row ∧ v.right+2 ≤ w.left

/-- A selection takes equally many tokens of each type. Any bijection
between the two sets pairs the tokens, and the gain and profile are
independent of that bijection. -/
structure GridSelection where
  up : Finset ℕ
  down : Finset ℕ
  equal : up.card = down.card

namespace GridSelection

def gain (p : GridSelection) (pos : ℕ → ℕ) : ℤ :=
  (∑ v ∈ p.down, (pos v : ℤ)) - (∑ v ∈ p.up, (pos v : ℤ))

def profile (p : GridSelection) (pos : ℕ → ℕ) (s : ℕ) : ℤ :=
  (∑ v ∈ p.up, ((s - pos v : ℕ) : ℤ)) - (∑ v ∈ p.down, ((s - pos v : ℕ) : ℤ))

def Inside (p : GridSelection) (pos : ℕ → ℕ) (U D : Finset ℕ) (lo hi : ℕ) : Prop :=
  p.up ⊆ U ∧ p.down ⊆ D ∧ ∀ v ∈ p.up ∪ p.down, lo ≤ pos v ∧ pos v ≤ hi

end GridSelection

namespace MarkedGrid

variable {n H q h r : ℕ}

def Realizes (G : MarkedGrid n H q) (w : GridVisit) (p : GridSelection) (g : ℕ) : Prop :=
  p.Inside (G.pos w.row) (G.up w.row) (G.down w.row)
    (G.mark w.row w.left) (G.mark w.row w.right) ∧
  p.gain (G.pos w.row) = g ∧
  ∀ s, s ≤ n → 0 ≤ p.profile (G.pos w.row) s ∧ p.profile (G.pos w.row) s ≤ g

/-- The entry z w v counts the units matched from w to v. The units
of a visit are the copies of its incident edges. The two copies of the
same edge with the same index are matched. -/
def incident (V : Finset GridVisit) (z : GridVisit → GridVisit → ℕ) (w : GridVisit) : ℕ :=
  ∑ v ∈ V, (z w v + z v w)

def HasExchange (G : MarkedGrid n H q) : Prop :=
  ∃ (V : Finset GridVisit) (z : GridVisit → GridVisit → ℕ), V.Nonempty ∧
    (∀ w ∈ V, w.Interior H q) ∧
    (∀ w ∈ V, ∀ v ∈ V, w ≠ v → w.Separated v) ∧
    (∀ w ∈ V, ∀ v ∈ V, 0 < z w v → w.Edge v) ∧
    ∀ w ∈ V, 0 < incident V z w ∧ ∃ p : GridSelection, G.Realizes w p (incident V z w)

/-- Retain a prefix of the rows and a prefix of the columns. -/
def restrict (G : MarkedGrid n H q) (hh : h ≤ H) (hr : r ≤ q) : MarkedGrid n h r where
  mark := G.mark
  up := G.up
  down := G.down
  pos := G.pos
  strict i a b hi hab hb := G.strict i a b (hi.trans_le hh) hab (hb.trans_le hr)
  mark_le i a hi ha := G.mark_le i a (hi.trans_le hh) (ha.trans_le hr)
  disjoint i hi := G.disjoint i (hi.trans_le hh)
  card_le i hi := G.card_le i (hi.trans_le hh)
  pos_le i v hi hv := G.pos_le i v (hi.trans_le hh) hv
  supply i a b hi ha hab hb := G.supply i a b (hi.trans_le hh) ha hab (hb.trans_le hr)
  localBalance i j hi hj := G.localBalance i j (hi.trans_le hh) (hj.trans_le hr)

theorem lift_exchange (G : MarkedGrid n H q) (hh : h ≤ H) (hr : r ≤ q) :
    (G.restrict hh hr).HasExchange → G.HasExchange := by
  rintro ⟨V, z, ne, hint, sep, allowed, count⟩
  refine ⟨V, z, ne, ?_, sep, allowed, count⟩
  intro w hw
  obtain ⟨hi, hu, hl, hlr, hv⟩ := hint w hw
  exact ⟨hi, hu.trans_le hh, hl, hlr, hv.trans_le hr⟩

end MarkedGrid

/-- The integer version of the balanced-grid conclusion. The constant
a gives a reciprocal coefficient for the logarithmic condition. -/
def BalancedGridLemma : Prop :=
  ∃ T₀ a : ℕ, 0 < a ∧ ∀ (T n H q : ℕ), T₀ ≤ T → T^5 + 2 ≤ H → 2^(3000*T) ≤ q →
    a * (Nat.log 2 n + 1) ≤ T^3 → ∀ G : MarkedGrid n H q, G.HasExchange

/-- The height bound D from the appendix, with the ceiling taken in base 2^T. -/
def gridDepth (T n : ℕ) : ℕ := 1 + Nat.clog (2^T) n

/-- Exact dimensions after restriction. -/
structure Obstruction where
  T : ℕ
  n : ℕ
  grid : MarkedGrid n (T^5 + 2) (2^(3000*T))
  noExchange : ¬grid.HasExchange

/-- The combinatorial obligation. A sequence with unbounded T²/D has a
subsequence satisfying this lower bound at every index. -/
def NoGrowingSequence : Prop :=
  ¬ ∃ f : ℕ → Obstruction, ∀ k, (k+1) * gridDepth (f k).T (f k).n < (f k).T^2

theorem uniform_bound_of_noGrowingSequence (h : NoGrowingSequence) :
    ∃ K : ℕ, 0 < K ∧ ∀ X : Obstruction, X.T^2 ≤ K * gridDepth X.T X.n := by
  by_contra! h'
  have one (k : ℕ) := h' (k+1) (Nat.succ_pos _)
  choose f hf using one
  exact h ⟨f, hf⟩

/-- Clear the denominator in D ≤ 2 + log₂(n)/T. -/
theorem gridDepth_mul_le {T : ℕ} (ht : 0 < T) (n : ℕ) :
    T * gridDepth T n ≤ 2*T + Nat.log 2 n := by
  let m := Nat.log 2 n
  have lo : T * (m / T) ≤ m := Nat.mul_div_le _ _
  have hi : m < T * (m / T + 1) := by
    rw [Nat.mul_succ]
    have := Nat.div_add_mod m T
    have := Nat.mod_lt m ht
    omega
  have h : Nat.clog (2^T) n ≤ m / T + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [← Nat.pow_mul]
    exact (Nat.lt_pow_of_log_lt (by decide) hi).le
  calc
    _ ≤ T * (1 + (m / T + 1)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)
    _ = 2*T + T*(m/T) := by ring
    _ ≤ _ := Nat.add_le_add_left lo _

/-- In a large obstruction the logarithm is at least T³/(2K). -/
theorem grid_log_lower {K T n : ℕ} (hk : 0 < K) (ht : 4*K ≤ T^2)
    (h : T^2 ≤ K * gridDepth T n) :
    T^3 ≤ 2*K * Nat.log 2 n := by
  have ht' : 0 < T := Nat.pos_of_ne_zero (by intro e; rw [e] at ht; simp at ht; omega)
  have cube : T^3 ≤ K * (2*T + Nat.log 2 n) := by
    calc
      _ = T^2*T := by ring
      _ ≤ K*gridDepth T n*T := Nat.mul_le_mul_right _ h
      _ = K * (T*gridDepth T n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (gridDepth_mul_le ht' _)
  have small : 4 * (K*T) ≤ T^3 := by
    rw [← Nat.mul_assoc, show T^3 = T^2*T by ring]
    exact Nat.mul_le_mul_right _ ht
  rw [show K * (2*T + Nat.log 2 n) = 2 * (K*T) + K * Nat.log 2 n by ring] at cube
  rw [Nat.mul_assoc]
  omega

/-- The final step of the grid argument. Retain exactly the required
prefix, apply the uniform obstruction bound and use a = 2K.
The extra unit in the integer logarithm makes the contradiction strict. -/
theorem balancedGrid_of_noGrowingSequence (h : NoGrowingSequence) : BalancedGridLemma := by
  obtain ⟨K, hk, bound⟩ := uniform_bound_of_noGrowingSequence h
  refine ⟨4*K, 2*K, by omega, ?_⟩
  intro T n H q ht hh hq hn G
  apply G.lift_exchange hh hq
  by_contra no
  have b : T^2 ≤ K * gridDepth T n := bound ⟨T, n, G.restrict hh hq, no⟩
  have lo := grid_log_lower hk (ht.trans (Nat.le_pow (by decide))) b
  rw [Nat.mul_succ] at hn
  omega

end BDR.Sharp
