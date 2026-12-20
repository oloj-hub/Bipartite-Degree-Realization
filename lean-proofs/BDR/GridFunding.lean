import BDR.GridVisits
import BDR.GridRoundingDefs
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Union

/-! A signed correction has a budget for each prefix and each suffix.
Disjoint corrections can be combined, adding their budgets. Positive
primary swaps on the two sides then keep the whole profile admissible. -/
namespace BDR.Sharp.GridSelection
open Finset
variable {U D : Finset ℕ} {pos : ℕ → ℕ} {a b l h : ℕ} {e : ℤ} {cost : ℝ}

def support (p : GridSelection) := p.up ∪ p.down

def empty : GridSelection := ⟨∅,∅,rfl⟩

structure Funded (p : GridSelection) (pos : ℕ → ℕ) (U D : Finset ℕ)
    (l h : ℕ) (e : ℤ) (cost : ℝ) : Prop where
  inside : p.Inside pos U D l h
  gain_eq : p.gain pos = e
  prefix_bound : ∀ s, |(p.profile pos s : ℝ)| ≤ cost
  suffix_bound : ∀ s, |((p.gain pos - p.profile pos s : ℤ) : ℝ)| ≤ cost

theorem empty_funded (pos : ℕ → ℕ) (U D : Finset ℕ) (l h : ℕ) :
    empty.Funded pos U D l h 0 0 := by
  constructor <;> simp [Inside,empty,profile,gain]

theorem profile_start (p : GridSelection) (pos : ℕ → ℕ) {s : ℕ}
    (h : ∀ v ∈ p.support, s ≤ pos v) : p.profile pos s = 0 := by
  have eq (A : Finset ℕ) (sub : A ⊆ p.support) :
      (∑ v ∈ A, ((s-pos v : ℕ) : ℤ)) = 0 :=
    sum_eq_zero fun i hi => by rw [Nat.sub_eq_zero_of_le (h _ (sub hi))]; rfl
  rw [profile,eq p.up subset_union_left,eq p.down subset_union_right,sub_zero]

theorem funded_of_mono {p : GridSelection} (inside : p.Inside pos U D l h)
    (mono : Monotone (p.profile pos) ∨ Antitone (p.profile pos)) :
    p.Funded pos U D l h (p.gain pos) |(p.gain pos : ℝ)| := by
  have bnd (s : ℕ) : (0 ≤ p.profile pos s ∧ p.profile pos s ≤ p.gain pos) ∨
      (p.gain pos ≤ p.profile pos s ∧ p.profile pos s ≤ 0) := by
    have eq := p.profile_end pos (s := max s h)
      fun v hv => (inside.2.2 v hv).2.trans (le_max_right _ _)
    have start := p.profile_zero pos
    rcases mono with hm|hm
    · exact .inl ⟨start.ge.trans (hm (Nat.zero_le _)),(hm (le_max_left _ _)).trans eq.le⟩
    · exact .inr ⟨eq.ge.trans (hm (le_max_left _ _)),(hm (Nat.zero_le _)).trans start.le⟩
  refine ⟨inside,rfl,?_,?_⟩
  · intro s
    suffices |p.profile pos s| ≤ |p.gain pos| by exact_mod_cast this
    rcases bnd s with k|k
    · rw [abs_of_nonneg k.1,abs_of_nonneg (k.1.trans k.2)]
      exact k.2
    · rw [abs_of_nonpos k.2,abs_of_nonpos (k.1.trans k.2)]
      omega
  · intro s
    suffices |p.gain pos - p.profile pos s| ≤ |p.gain pos| by exact_mod_cast this
    rcases bnd s with k|k
    · rw [abs_of_nonneg (sub_nonneg.mpr k.2),abs_of_nonneg (k.1.trans k.2)]
      omega
    · rw [abs_of_nonpos (sub_nonpos.mpr k.1),abs_of_nonpos (k.1.trans k.2)]
      omega

private theorem disjoint_sides {p q : GridSelection} (dis : Disjoint p.support q.support) :
    Disjoint p.up q.up ∧ Disjoint p.down q.down :=
  ⟨dis.mono subset_union_left subset_union_left, dis.mono subset_union_right subset_union_right⟩

def join (p q : GridSelection) (dis : Disjoint p.support q.support) : GridSelection :=
  ⟨p.up ∪ q.up,p.down ∪ q.down,by
    rw [card_union_of_disjoint (disjoint_sides dis).1,
      card_union_of_disjoint (disjoint_sides dis).2,p.equal,q.equal]⟩

variable {p q : GridSelection} {dis : Disjoint p.support q.support}

@[simp] theorem join_support :
    (p.join q dis).support = p.support ∪ q.support := by
  simp only [support,join]
  ac_rfl

@[simp] theorem join_gain : (p.join q dis).gain pos = p.gain pos + q.gain pos := by
  simp only [gain,join,sum_union (disjoint_sides dis).1,sum_union (disjoint_sides dis).2]
  omega

@[simp] theorem join_profile (s : ℕ) :
    (p.join q dis).profile pos s = p.profile pos s + q.profile pos s := by
  simp only [profile,join,sum_union (disjoint_sides dis).1,sum_union (disjoint_sides dis).2]
  omega

theorem Inside.weaken (inp : p.Inside pos U D l h) (hl : a ≤ l) (hr : h ≤ b) :
    p.Inside pos U D a b :=
  ⟨inp.1,inp.2.1,fun v hv =>
    ⟨hl.trans (inp.2.2 v hv).1,(inp.2.2 v hv).2.trans hr⟩⟩

theorem Inside.join (inp : p.Inside pos U D l h) (inq : q.Inside pos U D l h)
    (hd : Disjoint p.support q.support) : (p.join q hd).Inside pos U D l h := by
  refine ⟨union_subset inp.1 inq.1,union_subset inp.2.1 inq.2.1,?_⟩
  intro v hv
  change v ∈ (p.join q hd).support at hv
  rw [join_support] at hv
  exact (mem_union.mp hv).elim (inp.2.2 v) (inq.2.2 v)

theorem Funded.join {e' : ℤ} {c' : ℝ} (inp : p.Funded pos U D l h e cost)
    (inq : q.Funded pos U D l h e' c') (hd : Disjoint p.support q.support) :
    (p.join q hd).Funded pos U D l h (e+e') (cost+c') := by
  refine ⟨inp.inside.join inq.inside hd,by rw [join_gain,inp.gain_eq,inq.gain_eq],?_,?_⟩
  · intro s
    rw [join_profile,Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (inp.prefix_bound s) (inq.prefix_bound s))
  · intro s
    rw [join_gain,join_profile,add_sub_add_comm,Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (inp.suffix_bound s) (inq.suffix_bound s))

theorem bundle {ι : Type*} (S : Finset ι) {g : ι → ℤ} {w : ι → ℝ}
    {W : ι → Finset ℕ}
    (pieces : ∀ i ∈ S, ∃ p : GridSelection, p.support ⊆ W i ∧ p.Funded pos U D l h (g i) (w i))
    (distinct : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (W i) (W j)) :
    ∃ p : GridSelection, p.support ⊆ S.biUnion W ∧
      p.Funded pos U D l h (∑ i ∈ S, g i) (∑ i ∈ S, w i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨empty,by simp [support,empty],?_⟩
    simpa using empty_funded pos U D l h
  | @insert i S hi ih =>
    have mem (j) (hj : j ∈ S) : j ∈ insert i S := mem_insert_of_mem hj
    obtain ⟨p,sub,fp⟩ := pieces _ (mem_insert_self i S)
    obtain ⟨q,sub',fq⟩ := ih (fun j hj => pieces j (mem j hj))
      fun j hj k hk => distinct j (mem j hj) k (mem k hk)
    have dis : Disjoint p.support q.support := by
      apply Finset.disjoint_left.mpr
      intro a ha ha'
      obtain ⟨j,hj,hw⟩ := mem_biUnion.mp (sub' ha')
      exact Finset.disjoint_left.mp (distinct _ (mem_insert_self i S) j (mem j hj)
        (by rintro rfl; contradiction)) (sub ha) hw
    refine ⟨p.join q dis,?_,?_⟩
    · rw [join_support,biUnion_insert]
      exact union_subset_union sub sub'
    · rw [sum_insert hi,sum_insert hi]
      exact fp.join fq dis

end BDR.Sharp.GridSelection
