import BDR.Labels

/-!
Within a degree interval [L,U], the vertices selected at degrees above U
contribute a constant count and a linear excess. Two numbers thus suffice
to carry their contributions into the interval. The adjacent links determine
both numbers uniquely, starting with zero at the top.
-/

open Finset

namespace BDR.Sharp

variable {n m : ℕ}

def vertices (d : Fin n → ℕ) (L U : Grade n) : Finset (Fin n) :=
  univ.filter fun v => L.val ≤ d v ∧ d v ≤ U.val

def cnt (d : Fin n → ℕ) (R : Finset (Fin n)) (a : ℕ) (x : Grade n) : ℕ :=
  a + (R.filter fun v => x.val < d v).card

def geCnt (d : Fin n → ℕ) (R : Finset (Fin n)) (a : ℕ) (x : Grade n) : ℕ :=
  a + (R.filter fun v => x.val ≤ d v).card

def exc (d : Fin n → ℕ) (R : Finset (Fin n)) (a e : ℕ) (U x : Grade n) : ℕ :=
  e + (U.val - x.val) * a + excess d R x.val

/-- Stepping down from L to L-1 adds one unit of excess per selected vertex
of degree at least L. -/
def ProfileLink (d : Fin n → ℕ) (L U : Grade n) (R : Finset (Fin n))
    (a e a' e' : ℕ) : Prop :=
  a' = geCnt d R a L ∧ e' = exc d R a e U L + a'

def Matches (d : Fin n → ℕ) (s : Finset (Fin n)) (U : Grade n) (R : Finset (Fin n))
    (a e : ℕ) (x : Grade n) : Prop :=
  cnt d R a x = (s.filter fun v => x.val < d v).card ∧
  geCnt d R a x = (s.filter fun v => x.val ≤ d v).card ∧
  exc d R a e U x = excess d s x.val

variable {d : Fin n → ℕ} {b : Grade n → Grade m} {l u : Grade m → Grade n}
  {R : Grade m → Finset (Fin n)} {a e : Grade m → ℕ}

private theorem restricted_matches (d : Fin n → ℕ) (s : Finset (Fin n))
    {L U x : Grade n} (hL : L ≤ x) (hU : x ≤ U) :
    Matches d s U (s ∩ vertices d L U) (s.filter fun v => U.val < d v).card
      (excess d s U.val) x := by
  change L.val ≤ x.val at hL
  change x.val ≤ U.val at hU
  have hr : s ∩ vertices d L U = s.filter fun v => L.val ≤ d v ∧ d v ≤ U.val := by
    ext v
    simp [vertices]
  refine ⟨?_, ?_, ?_⟩
  · simp only [cnt, hr, filter_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> omega
  · simp only [geCnt, hr, filter_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> omega
  · simp only [exc, hr, excess, card_filter, Finset.mul_sum, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega

/-- Every global choice induces bounded, linked profiles that give the
correct counts and excess throughout each block. -/
theorem profiles_complete (hd : ∀ v, d v < n)
    (hf : ∀ i y, b y = i ↔ l i ≤ y ∧ y ≤ u i) (ord : ∀ i, l i ≤ u i)
    (hlast : u (Fin.last m) = Fin.last n)
    (hadj : ∀ j i : Grade m, j.val + 1 = i.val → (u j).val + 1 = (l i).val)
    (s : Finset (Fin n)) :
    let R := fun i => s ∩ vertices d (l i) (u i)
    let a := fun i => (s.filter fun v => (u i).val < d v).card
    let e := fun i => excess d s (u i).val
    (∀ i, a i ≤ n ∧ e i ≤ n^2) ∧
    (a (Fin.last m) = 0 ∧ e (Fin.last m) = 0) ∧
    (∀ j i : Grade m, j.val + 1 = i.val →
      ProfileLink d (l i) (u i) (R i) (a i) (e i) (a j) (e j)) ∧
    (∀ i x, b x = i → Matches d s (u i) (R i) (a i) (e i) x) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · exact (card_le_univ _).trans (by simp)
    · calc
        excess d s (u i).val ≤ ∑ _v ∈ s, n :=
          sum_le_sum fun v _ => (Nat.sub_le _ _).trans (hd v).le
        _ = s.card * n := by simp
        _ ≤ n^2 := by
          rw [pow_two]
          exact Nat.mul_le_mul_right _ (by simpa using card_le_univ s)
  · rw [hlast, Fin.val_last, card_filter, excess]
    constructor
    · exact sum_eq_zero fun v _ => if_neg (Nat.not_lt.mpr (hd v).le)
    · exact sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le (hd v).le
  · intro j i hij
    have h := restricted_matches d s (L := l i) le_rfl (ord i)
    rw [ProfileLink, h.2.1, h.2.2, ← hadj j i hij]
    constructor
    · simp only [Nat.succ_le_iff]
    · simp only [excess, card_filter, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      split_ifs <;> omega
  · intro i x hx
    exact restricted_matches d s ((hf i x).mp hx).1 ((hf i x).mp hx).2

/-- Linked profiles with zero top boundary reconstruct a single global
choice of vertices. -/
theorem profiles_sound (hd : ∀ v, d v < n)
    (hf : ∀ i y, b y = i ↔ l i ≤ y ∧ y ≤ u i) (ord : ∀ i, l i ≤ u i)
    (hlast : u (Fin.last m) = Fin.last n)
    (hadj : ∀ j i : Grade m, j.val + 1 = i.val → (u j).val + 1 = (l i).val)
    (hR : ∀ i, R i ⊆ vertices d (l i) (u i))
    (hz : a (Fin.last m) = 0 ∧ e (Fin.last m) = 0)
    (hlink : ∀ j i : Grade m, j.val + 1 = i.val →
      ProfileLink d (l i) (u i) (R i) (a i) (e i) (a j) (e j)) :
    ∃ s, ∀ i x, b x = i → Matches d s (u i) (R i) (a i) (e i) x := by
  let idx := fun v => b ⟨d v, Nat.lt_succ_of_lt (hd v)⟩
  let s := univ.filter fun v => v ∈ R (idx v)
  have hr (i) : s ∩ vertices d (l i) (u i) = R i := by
    ext v
    have hh : v ∈ vertices d (l i) (u i) ↔ idx v = i := by
      simp [idx, hf, vertices, Fin.le_def]
    simp only [s, mem_inter, mem_filter, mem_univ, true_and, hh]
    constructor
    · rintro ⟨hv, hi⟩
      rwa [hi] at hv
    · intro hv
      have hi := hh.mp (hR i hv)
      exact ⟨by rwa [hi], hi⟩
  obtain ⟨_, hz', hlink', hmatches⟩ := profiles_complete hd hf ord hlast hadj s
  simp only [hr] at hlink' hmatches
  have agree (i : Grade m) :
      a i = (s.filter fun v => (u i).val < d v).card ∧ e i = excess d s (u i).val := by
    induction i using Fin.reverseInduction with
    | last => exact ⟨hz.1.trans hz'.1.symm, hz.2.trans hz'.2.symm⟩
    | cast j ih =>
      have hl := hlink j.castSucc j.succ rfl
      have hl' := hlink' j.castSucc j.succ rfl
      rw [ih.1, ih.2] at hl
      have ha := hl.1.trans hl'.1.symm
      exact ⟨ha, hl.2.trans (by rw [ha]; exact hl'.2.symm)⟩
  refine ⟨s, ?_⟩
  intro i x hx
  rw [(agree i).1, (agree i).2]
  exact hmatches i x hx

end BDR.Sharp
