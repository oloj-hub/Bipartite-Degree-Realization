import BDR.Certificate
import BDR.Completeness
import BDR.Enumerate
import BDR.Soundness
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Deciding bipartite degree realization by table enumeration

Each layer is a subset of the same pool of entries. To bound the size of
the search it suffices to count all ordered pairs of short codes, including
codes rejected by the decoder. The numerical estimate bounds the input to
the machine construction. TMGradeSearch uses this estimate and the
checked table program to bound the actual running time.
-/

namespace BDR

variable {n : ℕ} {d : Fin n → ℕ}

/-- One bag can hold all n + 1 grades, so we can cap the width at n. -/
def capacity (n : ℕ) : ℕ := min n (2 * (width n + 1) - 1)

theorem one_bag (G : SimpleGraph (Grade n)) : HasPathwidthAtMost G n := by
  refine ⟨1,fun _ => Finset.univ, ⟨fun _ => ⟨0,Finset.mem_univ _⟩, ?_, ?_⟩, ?_⟩
  · exact fun _ _ _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
  · exact fun _ _ _ _ _ _ _ _ => Finset.mem_univ _
  · intro i
    simp [Grade]

theorem fits_capacity (h : Realizable d) : (tests d).Fits (capacity n) := by
  unfold capacity
  rcases le_total n (2 * (width n + 1) - 1) with small | large
  · rw [min_eq_left small]
    obtain ⟨s,c,hc⟩ := ranks_of_realizable h
    exact fits_of_ranks h.degree_lt hc (one_bag _)
  · rw [min_eq_right large]
    have hn : 2 ≤ n := by unfold width at large; omega
    obtain ⟨s,c,hc,hw⟩ := bounded_certificate hn h
    exact fits_of_ranks h.degree_lt hc hw

/-- Reject out-of-range degrees, then use the finite table recurrence. -/
theorem table_decision_iff (d : Fin n → ℕ) :
    ((∀ v, d v < n) ∧ (tests d).Accept (capacity n)) ↔
      ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ ∀ v, (G.neighborSet v).ncard = d v := by
  change _ ↔ Realizable d
  constructor
  · rintro ⟨hd, ha⟩
    obtain ⟨f, hf⟩ := (tests d).valid_of_accept ha
    obtain ⟨s, hs⟩ := valid_ranks hd hf
    exact hs.realizable
  · intro h
    exact ⟨h.degree_lt, (tests d).accept_of_fits (fits_capacity h)⟩

/-- Scanning all codes covers every possible table entry exactly once. -/
theorem unique_table_code (e : Entry n (Label n) (capacity n)) :
    ∃! c : Entry.Code n (Label n) (capacity n), Entry.decode c = some e := by
  exact ⟨e.encode, Entry.decode_encode e, fun _ h => (Entry.decode_eq_some_iff.mp h).symm⟩

/-- One initial bit, then a sequence of slots. Each nonempty slot
contains a grade, a label and a bit. -/
theorem table_code_count (n : ℕ) :
    Fintype.card (Entry.Code n (Label n) (capacity n)) =
      2 * (1 + 2 * (n + 1) * ((n + 1)^2 * (n^2 + 1))) ^ capacity n := by
  simp only [Entry.Code, Label, Grade, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_option, Nat.pow_two,
    Nat.add_comm, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- There are at most n^11 choices per slot, including padding.
The extra slot in the exponent absorbs the initial bit. -/
private theorem code_count_le (hn : 2 ≤ n) :
    Fintype.card (Entry.Code n (Label n) (capacity n)) ≤ n ^ (11 * (capacity n + 1)) := by
  have hp : 0 < n := by omega
  have add_one (p : ℕ) : n ^ p + 1 ≤ n ^ (p + 1) := by
    have h := Nat.pow_pos (n := p) hp
    rw [Nat.pow_succ]
    exact le_trans (by omega : n ^ p + 1 ≤ n ^ p * 2) (Nat.mul_le_mul_left _ hn)
  have hg : n + 1 ≤ n ^ 2 := by simpa using add_one 1
  have hs : 1 + 2 * (n + 1) * ((n + 1)^2 * (n^2 + 1)) ≤ n ^ 11 := by
    rw [Nat.add_comm]
    apply le_trans _ (add_one 10)
    apply Nat.add_le_add_right
    calc
      _ ≤ n * n^2 * ((n^2)^2 * n^3) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn hg)
          (Nat.mul_le_mul (Nat.pow_le_pow_left hg 2) (add_one 2))
      _ = n ^ 10 := by ring
  have hb : 2 ≤ n ^ 11 := hn.trans (Nat.le_pow (by decide))
  rw [table_code_count, Nat.pow_mul, Nat.pow_succ (n ^ 11), Nat.mul_comm 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hs _) hb

/-- Count all ordered pairs of codes, even those rejected by the decoder.
The factor n^p allows any fixed polynomial overhead per pair. -/
theorem table_code_pairs_bound (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    Fintype.card (Entry.Code n (Label n) (capacity n)) ^ 2 * n ^ p ≤
      2 ^ (2 ^ ((200 + p) * Nat.sqrt (Nat.log 2 n))) := by
  have hk : capacity n ≤ 2 * (width n + 1) - 1 := min_le_right _ _
  have hm := code_count_le hn
  have hr : 1 ≤ Nat.sqrt (Nat.log 2 n) := by
    have h : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
    exact Nat.sqrt_le_sqrt h
  have hp : p + 1 ≤ 2 ^ (p * Nat.sqrt (Nat.log 2 n)) :=
    (show p + 1 ≤ 2 ^ p from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ hr))
  -- Since k + 1 ≤ 2 * (width n + 1), squaring costs at most 44 * (width n + 1).
  have he : 11 * (capacity n + 1) * 2 + p ≤ (width n + 1) * 100 * (p + 1) := by
    have h := Nat.mul_le_mul_right p (show 1 ≤ (width n + 1) * 100 by omega)
    rw [Nat.mul_succ ((width n + 1) * 100) p]
    omega
  apply (Nat.mul_le_mul_right (n ^ p) (Nat.pow_le_pow_left hm 2)).trans
  rw [← Nat.pow_mul, ← Nat.pow_add]
  apply (Nat.pow_le_pow_right (by omega : 0 < n) he).trans
  rw [Nat.pow_mul n ((width n + 1) * 100)]
  apply (Nat.pow_le_pow_left (budget_le n hn) (p + 1)).trans
  rw [← Nat.pow_mul, Nat.add_mul 200, Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hp)

end BDR
