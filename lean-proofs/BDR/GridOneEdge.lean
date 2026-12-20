import BDR.GridTrajectories
import BDR.GridVisits
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-!
# Integer exchange on one edge

For the single edge in the low-visit argument, it suffices to compare
residues of a multiple of the first gain plus a packet total, modulo
the second gain. Two equal residues supply both repetition counts and
the signed correction. This avoids any assumption on their gcd.
-/

namespace BDR.Sharp

open Finset

variable {p q C : ℕ} {s : Finset ℕ}

private theorem collide (hc : 0 < C) (hq : 0 < q) (count : 2*C ≤ s.card)
    (diam : ∀ a ∈ s, ∀ b ∈ s, a < b + min p q) :
    ∃ i j a b : ℕ, j < i ∧ i ≤ q / (2*C) ∧ a ∈ s ∧ b ∈ s ∧
      i*p + a ≡ j*p + b [MOD q] := by
  let f : Fin (q / (2*C) + 1) × ↥s → Fin q :=
    fun x => ⟨(x.1.val*p + x.2.val) % q, Nat.mod_lt _ hq⟩
  have many : Fintype.card (Fin q) < Fintype.card (Fin (q / (2*C) + 1) × ↥s) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, Nat.mul_comm]
    exact (Nat.lt_mul_div_succ q (by omega : 0 < 2*C)).trans_le
      (Nat.mul_le_mul_right _ count)
  obtain ⟨⟨i, a⟩, ⟨j, b⟩, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f many
  have same : i.val*p + a.val ≡ j.val*p + b.val [MOD q] := congrArg Fin.val eq
  rcases lt_trichotomy j i with lt | rfl | gt
  · exact ⟨i, j, a, b, lt, Nat.le_of_lt_succ i.isLt, a.property, b.property, same⟩
  · have ha := diam _ a.property _ b.property
    have hb := diam _ b.property _ a.property
    have he : a.val = b.val := (same.add_left_cancel' _).eq_of_abs_lt (by rw [abs_lt]; omega)
    exact (ne (by rw [Subtype.ext he])).elim
  · exact ⟨j, i, b, a, gt, Nat.le_of_lt_succ j.isLt, b.property, a.property, same.symm⟩

/-- If the loss is at most C, both repetition counts fit the supplies.
The two packet totals can coincide when the uncorrected gains match. -/
theorem one_edge_exchange (hc : 0 < C) (hp : 2*C ≤ p) (hq : 0 < q)
    (count : 2*C ≤ s.card) (diam : ∀ a ∈ s, ∀ b ∈ s, a < b + min p q) :
    ∃ h k a b : ℕ, a ∈ s ∧ b ∈ s ∧ 0 < h ∧ 0 < k ∧ h*C ≤ q ∧ k*C ≤ p ∧
      h*p + a = k*q + b := by
  obtain ⟨i, j, a, b, lt, hi, ha, hb, eq⟩ := collide hc hq count diam
  have ab := diam a ha b hb
  have ba := diam b hb a ha
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have hpos : 0 < h := by omega
  have hp' : p ≤ h*p := Nat.le_mul_of_pos_left _ hpos
  rw [Nat.add_mul, Nat.add_assoc] at eq
  have dvd := (Nat.modEq_iff_dvd' (show b ≤ h*p + a by omega)).mp
    (eq.add_left_cancel' _).symm
  obtain ⟨k, hk⟩ := dvd
  rw [Nat.mul_comm q k] at hk
  have kpos : 0 < k := by
    by_contra! h0
    rw [show k = 0 by omega, Nat.zero_mul] at hk
    omega
  have cap : h * (2*C) ≤ q :=
    (Nat.mul_le_mul_right _ (show h ≤ q / (2*C) by omega)).trans (Nat.div_mul_le_self _ _)
  rw [← Nat.mul_assoc, Nat.mul_right_comm] at cap
  refine ⟨h, k, a, b, ha, hb, hpos, kpos, by omega, ?_, by omega⟩
  have bound : k*q ≤ h*p + q := by omega
  have h1 := Nat.mul_le_mul_right p cap
  have h2 := Nat.mul_le_mul_right q hp
  have h3 := Nat.mul_le_mul_right (2*C) bound
  apply Nat.le_of_mul_le_mul_right _ hq
  nlinarith only [h1, h2, h3]

variable {n H r : ℕ} {G : MarkedGrid n H r}

/-- Two ordered visits with one repeatable gain each. At the first
visit we may also realize any ordered difference of packet totals.
The first visit may be the upper or the lower one. -/
structure CorrectedEdge (G : MarkedGrid n H r) where
  w : GridVisit
  v : GridVisit
  hw : w.Interior H r
  hv : v.Interior H r
  edge : w.Edge v ∨ v.Edge w
  p : ℕ
  q : ℕ
  N : ℕ
  M : ℕ
  C : ℕ
  totals : Finset ℕ
  hc : 0 < C
  hp : 2*C ≤ p
  hq : 0 < q
  first : q ≤ N*C
  second : p ≤ M*C
  count : 2*C ≤ totals.card
  diam : ∀ a ∈ totals, ∀ b ∈ totals, a < b + min p q
  corrected : ∀ h, 0 < h → h ≤ N → ∀ a ∈ totals, ∀ b ∈ totals,
    ∃ P, G.Realizes w P (h*p + a - b)
  primary : ∀ k, 0 < k → k ≤ M → ∃ P, G.Realizes v P (k*q)

theorem CorrectedEdge.exchange (e : CorrectedEdge G) : G.HasExchange := by
  obtain ⟨h,k,a,b,ha,hb,hpos,kpos,hn,km,eq⟩ :=
    one_edge_exchange e.hc e.hp e.hq e.count e.diam
  have w := e.corrected h hpos (Nat.le_of_mul_le_mul_right (hn.trans e.first) e.hc) a ha b hb
  have v := e.primary k kpos (Nat.le_of_mul_le_mul_right (km.trans e.second) e.hc)
  rw [eq, Nat.add_sub_cancel] at w
  have pos := Nat.mul_pos kpos e.hq
  rcases e.edge with edge | edge
  · exact G.two_visits e.hw e.hv edge pos w v
  · exact G.two_visits e.hv e.hw edge pos v w

namespace Trajectory

/-- A low visit in the last quarter with a small height increase. -/
def Cheap (h : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) : Prop :=
  1000000000 ≤ S.card ∧ j ∈ S ∧ 3*S.card < 4*(S.filter (· ≤ j)).card ∧
    1000000 * (101 + (h j - h (j-1))) ≤ S.card

/-- The single-edge test needed for the second moment estimate.
The hypothesis supplies the ordered visits with their local choices. -/
theorem lateCost_of_corrected_edge {h : ℕ → ℕ} {S : Finset ℕ} (no : ¬G.HasExchange)
    (place : ∀ j, Cheap h S j → Nonempty (CorrectedEdge G)) : LateCost h S := by
  intro many j hj late
  by_contra! small
  obtain ⟨e⟩ := place j ⟨many,hj,late,small⟩
  exact no e.exchange

end Trajectory

end BDR.Sharp
