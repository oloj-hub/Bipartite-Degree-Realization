import BDR.VisitData

/-!
# The signed change made by a single visit

A visit sends the selected up tokens to R and the selected down tokens
to S. Since their counts agree, constant terms cancel. On X the grade
is the reflected position. On Y the change is the profile minus the gain.
-/

namespace BDR.Sharp
open Finset

variable {p : GridSelection} {d pos : ℕ → ℕ} {n k lo hi : ℕ} {x : Bool}

private def net (p : GridSelection) (f : ℕ → ℤ) : ℤ :=
  (∑ i ∈ p.up, f i) - (∑ i ∈ p.down, f i)

private theorem net_congr {f g : ℕ → ℤ}
    (he : ∀ i ∈ p.up ∪ p.down, f i = g i) : net p f = net p g :=
  congrArg₂ (· - ·)
    (sum_congr rfl fun i h => he i (mem_union_left _ h))
    (sum_congr rfl fun i h => he i (mem_union_right _ h))

private theorem net_const (p : GridSelection) (c : ℤ) : net p (fun _ => c) = 0 := by
  rw [net, sum_const, sum_const, p.equal, sub_self]

private theorem net_sub (p : GridSelection) (f g : ℕ → ℤ) :
    net p (fun i => f i - g i) = net p f - net p g := by
  unfold net
  rw [sum_sub_distrib, sum_sub_distrib, sub_sub_sub_comm]

private theorem net_positions (p : GridSelection) (pos : ℕ → ℕ) :
    net p (fun i => (pos i : ℤ)) = -p.gain pos := by
  rw [GridSelection.gain, neg_sub, net]

private theorem delta_net (d : ℕ → ℕ) (p : GridSelection) (z : ℕ) :
    delta d p z = net p (fun i => ((d i - z : ℕ) : ℤ)) := by
  rw [delta, Exchange.excess_val_map, Exchange.excess_val_map, Nat.cast_sum, Nat.cast_sum]
  rfl

private theorem change_of_positions
    (refl : x = true → ∀ v ∈ p.up ∪ p.down, pos v + d v = n)
    (inc : x = false → ∀ v ∈ p.up ∪ p.down, pos v = d v)
    (grades : ∀ v ∈ p.up ∪ p.down, lo ≤ d v ∧ d v ≤ hi) (top : hi ≤ n)
    (gain : p.gain pos = k)
    (bounds : ∀ z, z ≤ n → 0 ≤ p.profile pos z ∧ p.profile pos z ≤ k) :
    Change lo hi k x (delta d p) := by
  have total : net p (fun v => (d v : ℤ)) = if x then (k : ℤ) else -(k : ℤ) := by
    cases hx : x
    · rw [net_congr (g := fun v => (pos v : ℤ)) (fun v hv => by rw [inc hx v hv]),
        net_positions, gain]
      rfl
    · rw [net_congr (g := fun v => (n : ℤ) - (pos v : ℤ)) (fun v hv => by
        have := refl hx v hv
        omega), net_sub, net_const, net_positions, gain, zero_sub, neg_neg]
      rfl
  have after (z : ℕ) (hz : hi ≤ z) : delta d p z = 0 := by
    rw [delta_net, ← net_const p 0]
    apply net_congr
    intro v hv
    have := (grades v hv).2
    omega
  refine ⟨?_, after, ?_⟩
  · intro z hz
    rw [delta_net, ← total, ← sub_zero (net p (fun v => (d v : ℤ))),
      ← net_const p (z : ℤ), ← net_sub]
    apply net_congr
    intro v hv
    exact Nat.cast_sub (hz.trans (grades v hv).1)
  · intro z
    cases hx : x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hz : z ≤ n
      · have offset : net p (fun i => (z : ℤ) - (pos i : ℤ)) = p.gain pos := by
          rw [net_sub, net_const, net_positions, zero_sub, neg_neg]
        have eq : delta d p z = p.profile pos z - p.gain pos := by
          change _ = net p (fun v => ((z - pos v : ℕ) : ℤ)) - _
          rw [delta_net, ← offset, ← net_sub]
          apply net_congr
          intro v hv
          have := inc hx v hv
          omega
        have := bounds z hz
        omega
      · rw [after z (by omega)]
        omega
    · simp only [↓reduceIte]
      have eq : delta d p z = p.profile pos (n-z) := by
        rw [delta_net]
        apply net_congr
        intro v hv
        have := refl hx v hv
        omega
      rw [eq]
      exact bounds _ (Nat.sub_le _ _)

/-- Inclusive marks sit inside the half-open track span. Each selected
occurrence therefore lies in the stated closed grade interval. -/
theorem visit_change {n h q : ℕ} {G : Raw n h q} {d : ℕ → ℕ} {R S : Finset ℕ}
    {X : ℕ → Bool} {f g : ℕ → ℕ → ℕ} {w : GridVisit} {p : GridSelection} {k : ℕ}
    (C : G.ContactData n d R S X f g) (hw : w.Interior h q)
    (inside : p.Inside (G.pos w.row) S R
      (G.lo w.row (4*w.left+4)) (G.lo w.row (4*w.right+4)))
    (gain : p.gain (G.pos w.row) = k)
    (bounds : ∀ z, z ≤ n →
      0 ≤ p.profile (G.pos w.row) z ∧ p.profile (G.pos w.row) z ≤ k) :
    Change (vlo G X w) (vhi G X w) k (X w.row) (delta d p) ∧
      ∀ v ∈ p.up ∪ p.down, vlo G X w ≤ d v ∧ d v ≤ vhi G X w := by
  obtain ⟨_,hr,_,hlr,hq⟩ := hw
  have row : w.row < h := by omega
  have last : w.start + w.len = 4*w.right+4+1 := by
    unfold GridVisit.start GridVisit.len
    omega
  have right := C.tokens.bounds w.row (4*w.right+4) 1 row (by decide) (by omega)
  have top : vhi G X w ≤ n := by
    rw [vhi, OrderedGrid.Grid.high, last]
    split <;> omega
  have mem (v) (hv : v ∈ p.up ∪ p.down) : v ∈ G.up w.row ∪ G.down w.row := by
    rw [C.tokens.up _ row, C.tokens.down _ row]
    exact union_subset_union inside.1 inside.2.1 hv
  have refl (hx : X w.row = true) (v) (hv : v ∈ p.up ∪ p.down) :=
    C.tokens.dec w.row v row hx (mem v hv)
  have inc (hx : X w.row = false) (v) (hv : v ∈ p.up ∪ p.down) :=
    C.tokens.inc w.row v row hx (mem v hv)
  suffices grades : ∀ v ∈ p.up ∪ p.down, vlo G X w ≤ d v ∧ d v ≤ vhi G X w from
    ⟨change_of_positions refl inc grades top gain bounds, grades⟩
  intro v hv
  have pos := inside.2.2 v hv
  rw [vlo, vhi, OrderedGrid.Grid.low, OrderedGrid.Grid.high, last, GridVisit.start]
  cases hx : X w.row with
  | false =>
    have := inc hx v hv
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  | true =>
    have := refl hx v hv
    simp only [↓reduceIte]
    omega

end BDR.Sharp
