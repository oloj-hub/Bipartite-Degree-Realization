import BDR.Allocation
import BDR.Realization
import BDR.RankChoice
import BDR.Table

/-!
# Local comparison labels

A grade has a count, an excess and a choice of cutoff for that rank.
The count and excess refer to the first side. Subtraction from the total
supplies the quantities on the other side. At a given rank the decision
test needs one comparison only.
-/

open Finset
namespace BDR
variable {n : ℕ}

/-- Count strictly above the grade, excess above it, and the cutoff. -/
abbrev Label (n : ℕ) := Grade n × Fin (n^2 + 1) × Grade n

def tests (d : Fin n → ℕ) : Tests n (Label n) where
  ask _ a j := decide (a.2.2 = j)
  check i a j b := decide (
    (i = Fin.last n → a.1.val = 0 ∧ a.2.1.val = 0) ∧
    (i = 0 → 2 * a.2.1.val = ∑ v, d v) ∧
    (i.val + 1 = j.val →
      b.1.val ≤ a.1.val ∧
      a.1.val ≤ b.1.val + (univ.filter (fun v => d v = j.val)).card ∧
      a.2.1.val = b.2.1.val + a.1.val) ∧
    (a.2.2 = j → 2 * (j.val * i.val + b.2.1.val + excess d univ i.val) ≤
      (∑ v, d v) + 2 * a.2.1.val))

/-- The row tests for the chosen cutoffs. -/
def Ranks (d : Fin n → ℕ) (s : Finset (Fin n)) (c : Grade n → Grade n) : Prop :=
  (∑ v ∈ s, d v) = (∑ v ∈ sᶜ, d v) ∧
    ∀ i, (c i).val * i.val + excess d s (c i).val + excess d sᶜ i.val ≤ ∑ v ∈ s, d v

variable {d : Fin n → ℕ} {s : Finset (Fin n)} {c : Grade n → Grade n}

theorem Ranks.realizable (h : Ranks d s c) : Realizable d := by
  apply realizable_of_row_admissible s h.1
  intro y hy
  let i : Grade n := ⟨y, by omega⟩
  exact ⟨(c i).val, Nat.le_of_lt_succ (c i).isLt, h.2 i⟩

private lemma full_excess (d : Fin n → ℕ) (s : Finset (Fin n)) (i : ℕ) :
    excess d s i + excess d sᶜ i = excess d univ i :=
  sum_add_sum_compl s (fun v => d v - i)

private lemma row_iff (hs : (∑ v ∈ s, d v) = ∑ v ∈ sᶜ, d v) (i j : ℕ) :
    2 * (j * i + excess d s j + excess d univ i) ≤ (∑ v, d v) + 2 * excess d s i ↔
    j * i + excess d s j + excess d sᶜ i ≤ ∑ v ∈ s, d v := by
  have h := sum_add_sum_compl s d
  have u := full_excess d s i
  omega

theorem valid_ranks (hd : ∀ v, d v < n) {f : Grade n → Label n}
    (hf : (tests d).Valid f) : ∃ s, Ranks d s (fun i => (f i).2.2) := by
  have checks (i j) (h : (tests d).needs i (f i) j) := hf i j h
  simp only [tests, decide_eq_true_eq] at checks
  have self (i : Grade n) := checks i i (Or.inl rfl)
  have top := (self (Fin.last n)).1 rfl
  have bound : ProfileOK d (fun i => (f i).1.val) (fun i => (f i).2.1.val) := by
    refine ⟨top.1,top.2,?_⟩
    intro i j h
    exact (checks i j (Or.inr (Or.inl h))).2.2.1 h
  obtain ⟨s, _, he⟩ := (profileOK_iff hd).mp bound
  have hs : (∑ v ∈ s, d v) = ∑ v ∈ sᶜ, d v := by
    have hz := (self 0).2.1 rfl
    rw [he 0] at hz
    simp only [Fin.val_zero, excess, Nat.sub_zero] at hz
    have h := sum_add_sum_compl s d
    omega
  refine ⟨s,hs,?_⟩
  intro i
  let j := (f i).2.2
  have hc := (checks i j (Or.inr (Or.inr (Or.inr (decide_eq_true rfl))))).2.2.2 rfl
  rw [he j, he i] at hc
  exact (row_iff hs i.val j.val).mp hc

private theorem excess_le (hd : ∀ v, d v < n) (s : Finset (Fin n)) (z : ℕ) :
    excess d s z ≤ n^2 := by
  calc
    _ ≤ ∑ _v ∈ s, n := sum_le_sum fun v _ => (Nat.sub_le _ _).trans (hd v).le
    _ = s.card * n := by simp
    _ ≤ n^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by simpa using card_le_univ s)

/-- A certificate can be recorded using the polynomial label alphabet. -/
def labels (hd : ∀ v, d v < n) (s : Finset (Fin n)) (c : Grade n → Grade n)
    (i : Grade n) : Label n :=
  (⟨(s.filter (fun v => i.val < d v)).card, Nat.lt_succ_of_le (by
      simpa using card_le_univ (s.filter (fun v => i.val < d v)))⟩,
    ⟨excess d s i.val, Nat.lt_succ_of_le (excess_le hd s i.val)⟩, c i)

theorem labels_valid (hd : ∀ v, d v < n) (h : Ranks d s c) :
    (tests d).Valid (labels hd s c) := by
  have hp := profileOK_of_subset hd s
  intro i j _
  simp only [tests, labels, decide_eq_true_eq]
  refine ⟨?_, ?_, hp.2.2 i j, ?_⟩
  · rintro rfl
    exact ⟨hp.1,hp.2.1⟩
  · rintro rfl
    simp only [Fin.val_zero, excess, Nat.sub_zero]
    have hs := h.1
    have he := sum_add_sum_compl s d
    omega
  · rintro rfl
    exact (row_iff h.1 _ _).mpr (h.2 i)

def comparisons (c : Grade n → Grade n) : SimpleGraph (Grade n) :=
  SimpleGraph.fromRel fun i j =>
    i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ c i = j

theorem witness_eq (d : Fin n → ℕ) (f : Grade n → Label n) :
    (tests d).witness f = comparisons (fun i => (f i).2.2) := by
  ext i j
  simp only [Tests.witness, comparisons, SimpleGraph.fromRel_adj, Tests.needs, tests,
    decide_eq_true_eq]

theorem fits_of_ranks {k : ℕ} (hd : ∀ v, d v < n) (h : Ranks d s c)
    (hw : HasPathwidthAtMost (comparisons c) k) : (tests d).Fits k := by
  refine ⟨labels hd s c, labels_valid hd h, ?_⟩
  rw [witness_eq]
  exact hw

theorem ranks_of_realizable (h : Realizable d) : ∃ s c, Ranks d s c := by
  obtain ⟨s,hs,rows⟩ := h.row_admissible
  have hchoose (i : Grade n) : ∃ x : Grade n,
      x.val * i.val + excess d s x.val + excess d sᶜ i.val ≤ ∑ v ∈ s, d v := by
    obtain ⟨x, hx, he⟩ := rows i.val (Nat.le_of_lt_succ i.isLt)
    exact ⟨⟨x, Nat.lt_succ_of_le hx⟩,he⟩
  exact ⟨s,_,hs,fun i => (hchoose i).choose_spec⟩

end BDR
