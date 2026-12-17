import BDR.Labels
import BDR.ContactData

/-!
# Counts between contacts on the greedy staircase

A contact is an endpoint or a point at which the direction changes.
At an interior turn the vertical run reaches the left count and the
horizontal run reaches the right count. We compare these points with
contacts on the neighboring tracks.
-/

namespace BDR

open Relation OrderedGrid.Grid

variable {n : ℕ} {T : ℕ → ℕ → ℤ} {x y z w : ℕ}

private abbrev State := (ℕ × ℕ) × Bool

/-- The two endpoints and the direction changes on the greedy path. -/
def GreedyContact (n : ℕ) (T : ℕ → ℕ → ℤ) (x y : ℕ) : Prop :=
  (x = n ∧ y = 0) ∨ (x = 0 ∧ y = n) ∨
    ∃ b q, ReflTransGen (greedyStep n T) ((n,0),true) ((x,y),b) ∧
      greedyStep n T ((x,y),b) q ∧ q.2 ≠ b ∧ q.1.2 ≤ n

/-- When comparing two prefixes, both must stay inside the square. -/
private def boundedStep (n : ℕ) (T : ℕ → ℕ → ℤ) (p q : State) : Prop :=
  greedyStep n T p q ∧ q.1.2 ≤ n

private theorem step_mono {p q : State} (h : greedyStep n T p q) :
    q.1.1 ≤ p.1.1 ∧ p.1.2 ≤ q.1.2 := by
  rcases h.1.2.2 with h | h <;> omega

private theorem path_mono {p q : State} (h : ReflTransGen (greedyStep n T) p q) :
    q.1.1 ≤ p.1.1 ∧ p.1.2 ≤ q.1.2 := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | tail _ hs ih =>
    have := step_mono hs
    omega

private theorem bounded_prefix {p q : State} (h : ReflTransGen (greedyStep n T) p q)
    (hq : q.1.2 ≤ n) : ReflTransGen (boundedStep n T) p q := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact (ih ((step_mono hs).2.trans hq)).tail ⟨hs, hq⟩

private theorem step_left {p q : State} (h : greedyStep n T p q) (hq : q.2 = true) :
    p.1.1 = q.1.1 + 1 ∧ p.1.2 = q.1.2 := by
  have hl := h.2.1.mp hq
  rcases h.1.2.2 with h | h
  · exact h
  · omega

private theorem step_up {p q : State} (h : greedyStep n T p q) (hq : q.2 = false) :
    p.1.1 = q.1.1 ∧ p.1.2 + 1 = q.1.2 := by
  rcases h.1.2.2 with hs | hs
  · exact (Bool.false_ne_true (hq.symm.trans (h.2.1.mpr hs.1))).elim
  · exact hs

private theorem no_branch {p q r : State} (hq : boundedStep n T p q)
    (hr : boundedStep n T p r) (hleft : q.2 = true) (hup : r.2 = false) : False := by
  have h₁ := step_left hq.1 hleft
  have h₂ := step_up hr.1 hup
  cases h : p.2 with
  | true =>
    have hgood : 0 ≤ T (p.1.1 - 1) p.1.2 := by
      rw [h₁.1, h₁.2, Nat.add_sub_cancel]
      exact hq.1.1.2.1
    exact Bool.false_ne_true (hup.symm.trans (hr.1.2.2.1 h (by omega) hgood))
  | false =>
    have hgood : 0 ≤ T p.1.1 (p.1.2 + 1) := by
      rw [h₂.1, h₂.2]
      exact hr.1.1.2.1
    have := hr.2
    exact Bool.false_ne_true ((hq.1.2.2.2 h (by omega) hgood).symm.trans hleft)

private theorem step_unique : Relator.RightUnique (boundedStep n T) := by
  intro p q r hq hr
  cases h₁ : q.2 <;> cases h₂ : r.2
  · have h := step_up hq.1 h₁
    have k := step_up hr.1 h₂
    exact Prod.ext (Prod.ext (by omega) (by omega)) (h₁.trans h₂.symm)
  · exact (no_branch hr hq h₂ h₁).elim
  · exact (no_branch hq hr h₁ h₂).elim
  · have h := step_left hq.1 h₁
    have k := step_left hr.1 h₂
    exact Prod.ext (Prod.ext (by omega) (by omega)) (h₁.trans h₂.symm)

theorem greedy_prefixes_comparable {p q : (ℕ × ℕ) × Bool}
    (hp : ReflTransGen (greedyStep n T) ((n,0),true) p) (hpn : p.1.2 ≤ n)
    (hq : ReflTransGen (greedyStep n T) ((n,0),true) q) (hqn : q.1.2 ≤ n) :
    (p.1.1 ≤ q.1.1 ∧ q.1.2 ≤ p.1.2) ∨ (q.1.1 ≤ p.1.1 ∧ p.1.2 ≤ q.1.2) := by
  rcases ReflTransGen.total_of_right_unique step_unique
      (bounded_prefix hp hpn) (bounded_prefix hq hqn) with h | h
  · exact Or.inr (path_mono (h.mono fun _ _ hs => hs.1))
  · exact Or.inl (path_mono (h.mono fun _ _ hs => hs.1))

namespace GreedyContact

theorem bounds (h : GreedyContact n T x y) : x ≤ n ∧ y ≤ n := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hp, hs, _, hq⟩
  · exact ⟨le_rfl, Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _, le_rfl⟩
  · exact ⟨(path_mono hp).1, (step_mono hs).2.trans hq⟩

theorem admissible (h : GreedyContact n T x y) (start : 0 ≤ T n 0)
    (finish : 0 ≤ T 0 n) : 0 ≤ T x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _, hs, _, _⟩
  · exact start
  · exact finish
  · exact hs.1.1

private theorem compare_prefix {p : State} (h : GreedyContact n T x y)
    (hp : ReflTransGen (greedyStep n T) ((n,0),true) p) (hpn : p.1.2 ≤ n) :
    (x ≤ p.1.1 ∧ p.1.2 ≤ y) ∨ (p.1.1 ≤ x ∧ y ≤ p.1.2) := by
  have hy := h.bounds.2
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hq, _, _, _⟩
  · exact Or.inr (path_mono hp)
  · exact Or.inl ⟨Nat.zero_le _, hpn⟩
  · exact greedy_prefixes_comparable hq hy hp hpn

theorem comparable (h : GreedyContact n T x y) (k : GreedyContact n T z w) :
    (x ≤ z ∧ w ≤ y) ∨ (z ≤ x ∧ y ≤ w) := by
  have hw := k.bounds.2
  rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hp, _, _, _⟩
  · exact Or.inl ⟨h.bounds.1, Nat.zero_le _⟩
  · exact Or.inr ⟨Nat.zero_le _, h.bounds.2⟩
  · exact h.compare_prefix hp hw

theorem antitone (h : GreedyContact n T x y) (k : GreedyContact n T z w)
    (hx : x < z) : w ≤ y := by
  have := h.comparable k
  omega

end GreedyContact
end BDR


namespace BDR

open Relation OrderedGrid.Grid

variable {n : ℕ} {T : ℕ → ℕ → ℤ} {x y : ℕ}

private abbrev Prefix (n : ℕ) (T : ℕ → ℕ → ℤ) (p : State) :=
  ReflTransGen (greedyStep n T) ((n,0),true) p

/-- Trace a vertical run back to its first upward step. -/
private theorem vertical_start {p : State} (hp : Prefix n T p) (hdir : p.2 = false) :
    ∃ a, a < p.1.2 ∧ Prefix n T ((p.1.1,a),true) ∧
      greedyStep n T ((p.1.1,a),true) ((p.1.1,a+1),false) := by
  induction hp with
  | refl => contradiction
  | @tail q p h hs ih =>
    obtain ⟨hx,hy⟩ := step_up hs hdir
    cases hq : q.2 with
    | false =>
      rw [← hx]
      obtain ⟨a,ha,hp'⟩ := ih hq
      exact ⟨a,by omega,hp'⟩
    | true =>
      have he : ((p.1.1,q.1.2),true) = q := Prod.ext (Prod.ext hx.symm rfl) hq.symm
      have hf : ((p.1.1,q.1.2+1),false) = p := Prod.ext (Prod.ext rfl hy) hdir.symm
      exact ⟨q.1.2, by omega, by rw [he]; exact h, by rw [he, hf]; exact hs⟩

/-- The initial horizontal run on row zero has no preceding upward step. -/
private theorem horizontal_start {p : State} (hp : Prefix n T p) (hdir : p.2 = true)
    (hpos : 0 < p.1.2) :
    ∃ a, Prefix n T ((a+1,p.1.2),false) ∧
      greedyStep n T ((a+1,p.1.2),false) ((a,p.1.2),true) := by
  induction hp with
  | refl => exact (Nat.not_lt_zero _ hpos).elim
  | @tail q p h hs ih =>
    obtain ⟨hx,hy⟩ := step_left hs hdir
    cases hq : q.2 with
    | true =>
      rw [← hy]
      exact ih hq (hy.symm ▸ hpos)
    | false =>
      have he : ((p.1.1+1,p.1.2),false) = q := Prod.ext (Prod.ext hx.symm hy.symm) hq.symm
      have hf : ((p.1.1,p.1.2),true) = p := Prod.ext rfl hdir.symm
      exact ⟨p.1.1, by rw [he]; exact h, by rw [he, hf]; exact hs⟩

private theorem GreedyContact.vertical (h : GreedyContact n T x y) (hx : 0 < x)
    (hxn : x < n) :
    ∃ a, Prefix n T ((x,a),true) ∧ greedyStep n T ((x,a),true) ((x,a+1),false) := by
  rcases h with h | h | ⟨b,q,hp,hs,hb,_⟩
  · omega
  · omega
  · cases b with
    | false =>
      obtain ⟨a,_,hh⟩ := vertical_start hp rfl
      exact ⟨a,hh⟩
    | true =>
      have hq : q.2 = false := Bool.eq_false_iff.mpr hb
      have he : x = q.1.1 := (step_up hs hq).1
      rw [he]
      obtain ⟨a,_,hh⟩ := vertical_start (hp.tail hs) hq
      exact ⟨a,hh⟩

private theorem GreedyContact.horizontal (h : GreedyContact n T x y) (hy : 0 < y)
    (hyn : y < n) :
    ∃ a, Prefix n T ((a+1,y),false) ∧ greedyStep n T ((a+1,y),false) ((a,y),true) := by
  rcases h with h | h | ⟨b,q,hp,hs,hb,_⟩
  · omega
  · omega
  · cases b with
    | true => exact horizontal_start hp rfl hy
    | false =>
      have hq : q.2 = true := Bool.eq_true_of_not_eq_false hb
      have he : y = q.1.2 := (step_left hs hq).2
      rw [he]
      exact horizontal_start (hp.tail hs) hq (he ▸ hy)

/-- Once a run has begun, the greedy rule continues through the next
admissible points in that direction. -/
private theorem climb {a b : ℕ} (hp : Prefix n T ((x,a),false)) (hab : a ≤ b)
    (good : ∀ z, a ≤ z → z ≤ b → 0 ≤ T x z) : Prefix n T ((x,b),false) := by
  induction b, hab using Nat.le_induction with
  | base => exact hp
  | succ b hb ih =>
    have hp' := ih (fun z ha hz => good z ha (Nat.le_succ_of_le hz))
    refine hp'.tail ⟨⟨good b hb (Nat.le_succ _), good (b+1) (Nat.le_succ_of_le hb) le_rfl,
      Or.inr ⟨rfl, rfl⟩⟩, ?_, ?_, fun _ _ _ => rfl⟩
    · exact iff_of_false Bool.false_ne_true (Nat.ne_of_lt (Nat.lt_succ_self x))
    · intro h
      contradiction

private theorem cross {a b : ℕ} (hp : Prefix n T ((b,y),true)) (hab : a ≤ b)
    (good : ∀ z, a ≤ z → z ≤ b → 0 ≤ T z y) : Prefix n T ((a,y),true) := by
  induction b, hab using Nat.le_induction with
  | base => exact hp
  | succ b hb ih =>
    apply ih _ (fun z ha hz => good z ha (Nat.le_succ_of_le hz))
    refine hp.tail ⟨⟨good (b+1) (Nat.le_succ_of_le hb) le_rfl, good b hb (Nat.le_succ _),
      Or.inl ⟨rfl, rfl⟩⟩, iff_of_true rfl rfl, fun _ _ _ => rfl, ?_⟩
    intro h
    contradiction

end BDR


namespace BDR

open Relation OrderedGrid.Grid

variable {n : ℕ} {d : Fin n → ℕ} {s : Finset (Fin n)} {x y : ℕ}

/-- In the interior of the square the vertical run through a turn contains
the ordinate equal to the number of left degrees at least x. -/
theorem GreedyContact.vertical_count
    (h : GreedyContact n (rankSlack d s) x y) (hx : 0 < x) (hxn : x < n)
    (rows : ∀ b ≤ n, ∃ a ≤ n, 0 ≤ rankSlack d s a b) :
    ReflTransGen (greedyStep n (rankSlack d s)) ((n,0),true)
      ((x,rankCount d s x),false) := by
  cases x with
  | zero => omega
  | succ x =>
    obtain ⟨a,hp,hs⟩ := h.vertical hx hxn
    have hgood : 0 ≤ rankSlack d s (x+1) a := hs.1.1
    have hbad : rankSlack d s x a < 0 := by
      apply lt_of_not_ge
      intro h'
      exact Bool.false_ne_true (hs.2.2.1 rfl hx h')
    have ha : a ≤ n := by
      have h₁ := rankSlack_left d s x a
      have h₂ := rankCount_le d s (x+1)
      omega
    obtain ⟨ha', hg⟩ := staircase_blocked_left
      (rankCount_antitone d s) (rankCount_antitone d sᶜ) (fun i _ => rankCount_le d s i)
      (fun i j _ _ => rankSlack_left d s i j) (fun i j _ _ => rankSlack_up d s i j)
      rows (Nat.lt_of_succ_lt hxn) ha hgood hbad
    exact climb (hp.tail hs) ha' fun i hi => hg i (Nat.le_of_succ_le hi)

/-- On the horizontal run, the abscissa counts right degrees above y. -/
theorem GreedyContact.horizontal_count
    (h : GreedyContact n (rankSlack d s) x y) (hy : 0 < y) (hyn : y < n)
    (cols : ∀ a ≤ n, ∃ b ≤ n, 0 ≤ rankSlack d s a b) :
    ReflTransGen (greedyStep n (rankSlack d s)) ((n,0),true)
      ((rankCount d sᶜ (y+1),y),true) := by
  obtain ⟨a,hp,hs⟩ := h.horizontal hy hyn
  have hgood : 0 ≤ rankSlack d s (a+1) y := hs.1.1
  have hbad : rankSlack d s (a+1) (y+1) < 0 := by
    apply lt_of_not_ge
    intro h'
    exact Bool.false_ne_true (hs.2.2.2 rfl hyn h').symm
  have ha : a + 1 ≤ n := (path_mono hp).1
  obtain ⟨ha',hg⟩ := staircase_blocked_up
    (rankCount_antitone d s) (rankCount_antitone d sᶜ)
    (fun i j _ _ => rankSlack_left d s i j) (fun i j _ _ => rankSlack_up d s i j)
    cols ha hyn hgood hbad
  exact cross (hp.tail hs) (Nat.le_of_lt_succ ha') fun i hi hj => hg i hi (Nat.le_succ_of_le hj)

end BDR

namespace BDR

open OrderedGrid.Grid

variable {n : ℕ} {d : Fin n → ℕ} {s : Finset (Fin n)} {x y u v z w : ℕ}

/-- Passing from the indexed split to its two multisets preserves counts. -/
theorem countGE_rankCount (d : Fin n → ℕ) (s : Finset (Fin n)) (z : ℕ) :
    Exchange.countGE (s.val.map d) z = rankCount d s z := by
  rw [rankCount, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  simp only [Exchange.countGE, Multiset.map_map, Function.comp_def, apply_ite Nat.cast,
    Nat.cast_one, Nat.cast_zero]
  rfl

/-- The other two contacts can occur in either order on the staircase. -/
theorem GreedyContact.bracket_first
    (h : GreedyContact n (rankSlack d s) x y)
    (l : GreedyContact n (rankSlack d s) u v)
    (r : GreedyContact n (rankSlack d s) z w)
    (mid : u < x ∧ x < z ∨ z < x ∧ x < u)
    (rows : ∀ b ≤ n, ∃ a ≤ n, 0 ≤ rankSlack d s a b) :
    Bracket (s.val.map d) x v w := by
  have hl := l.bounds
  have hr := r.bounds
  have hp := h.vertical_count (by omega) (by omega) rows
  have hb := rankCount_le d s x
  have h₁ := l.compare_prefix hp hb
  have h₂ := r.compare_prefix hp hb
  dsimp only at h₁ h₂
  refine ⟨rankCount d s x, ?_, ?_, by omega, by omega⟩
  · rw [countGE_rankCount]
    exact Int.ofNat_le.mpr (rankCount_antitone d s (Nat.le_succ x))
  · rw [countGE_rankCount]

theorem GreedyContact.bracket_second
    (h : GreedyContact n (rankSlack d s) x y)
    (l : GreedyContact n (rankSlack d s) u v)
    (r : GreedyContact n (rankSlack d s) z w)
    (mid : v < y ∧ y < w ∨ w < y ∧ y < v)
    (cols : ∀ a ≤ n, ∃ b ≤ n, 0 ≤ rankSlack d s a b) :
    Bracket (sᶜ.val.map d) y u z := by
  have hl := l.bounds
  have hr := r.bounds
  have hp := h.horizontal_count (by omega) (by omega) cols
  have hb := h.bounds.2
  have h₁ := l.compare_prefix hp hb
  have h₂ := r.compare_prefix hp hb
  dsimp only at h₁ h₂
  refine ⟨rankCount d sᶜ (y+1), ?_, ?_, by omega, by omega⟩
  · rw [countGE_rankCount]
  · rw [countGE_rankCount]
    exact Int.ofNat_le.mpr (rankCount_antitone d sᶜ (Nat.le_succ y))

end BDR


namespace BDR

open Relation

variable {n : ℕ} {T : ℕ → ℕ → ℤ} {x y z w : ℕ}

/-- At row y below the last one we take the abscissa just before
the step to row y+1. On the last row we take the final corner. -/
private def RowExit (n : ℕ) (T : ℕ → ℕ → ℤ) (x y : ℕ) : Prop :=
  (x = 0 ∧ y = n) ∨ (y < n ∧ ∃ b, Prefix n T ((x,y),b) ∧
    greedyStep n T ((x,y),b) ((x,y+1),false))

private theorem exit_before {p : State} (hp : Prefix n T p)
    (hpn : p.1.2 ≤ n) (hy : y < p.1.2) : ∃ x, RowExit n T x y := by
  induction hp with
  | refl => exact (Nat.not_lt_zero _ hy).elim
  | @tail q p h hs ih =>
    by_cases hq : y < q.1.2
    · exact ih ((step_mono hs).2.trans hpn) hq
    have hpdir : p.2 = false := by
      cases hd : p.2 with
      | false => rfl
      | true =>
        have := step_left hs hd
        omega
    obtain ⟨hx, hinc⟩ := step_up hs hpdir
    have hpre : ((q.1.1,y),q.2) = q := Prod.ext (Prod.ext rfl (by dsimp only; omega)) rfl
    have hpost : ((q.1.1,y+1),false) = p := Prod.ext (Prod.ext hx (by dsimp only; omega)) hpdir.symm
    exact ⟨q.1.1, Or.inr ⟨hy.trans_le hpn,q.2,by rw [hpre]; exact h,
      by rw [hpre,hpost]; exact hs⟩⟩

private theorem RowExit.antitone (h : RowExit n T x y) (k : RowExit n T z w)
    (hyw : y ≤ w) : z ≤ x := by
  rcases k with ⟨rfl, _⟩ | ⟨hw,b,hz,hs⟩
  · exact Nat.zero_le _
  rcases h with ⟨_, rfl⟩ | ⟨hy,a,hx,_⟩
  · omega
  have h₁ := greedy_prefixes_comparable hx hy.le (hz.tail hs) hw
  dsimp only at h₁
  omega

private theorem RowExit.anchor (h : RowExit n T x y) :
    ∃ a, a ≤ y ∧ RowExit n T x a ∧ GreedyContact n T x a := by
  rcases h with h | ⟨hy,b,hp,hs⟩
  · exact ⟨y,le_rfl,Or.inl h,Or.inr (Or.inl h)⟩
  · cases b with
    | true =>
      exact ⟨y,le_rfl,Or.inr ⟨hy,true,hp,hs⟩,
        Or.inr (Or.inr ⟨true,_,hp,hs,Bool.false_ne_true,hy⟩)⟩
    | false =>
      obtain ⟨a, ha, h₁, h₂⟩ := vertical_start hp rfl
      have hb : a < n := lt_trans ha hy
      exact ⟨a,ha.le,Or.inr ⟨hb,true,h₁,h₂⟩,
        Or.inr (Or.inr ⟨true,_,h₁,h₂,Bool.false_ne_true,hb⟩)⟩

private theorem RowExit.bound (h : RowExit n T x y) : x ≤ n := by
  rcases h with ⟨rfl,_⟩ | ⟨_,_,hp,_⟩
  · exact Nat.zero_le _
  · exact (path_mono hp).1

variable {d : Fin n → ℕ} {s : Finset (Fin n)}

/-- The final corner also has zero slack. -/
theorem rankSlack_finish (hd : ∀ v, d v < n) (s : Finset (Fin n)) :
    rankSlack d s 0 n = 0 := by
  have he : excess d sᶜ n = 0 := Finset.sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (hd i).le
  simp [rankSlack, he, show excess d s 0 = ∑ i ∈ s, d i by simp [excess]]

/-- Choose the last point of each row. The rows with a common cutoff form
an interval, and a turn or endpoint on that interval witnesses the cutoff. -/
theorem anchored_ranks_of_rows (hd : ∀ v, d v < n)
    (hs : (∑ i ∈ s, d i) = ∑ i ∈ sᶜ, d i)
    (rows : ∀ y ≤ n, ∃ x ≤ n, x * y + excess d s x + excess d sᶜ y ≤ ∑ i ∈ s, d i) :
    ∃ c : Grade n → Grade n, Ranks d s c ∧ Antitone c ∧
      ∀ i, ∃ j, c j = c i ∧ GreedyContact n (rankSlack d s) (c j).val j.val := by
  obtain ⟨_,e,walk⟩ := rankChoice_of_rows hd hs rows
  have ex (i : Grade n) : ∃ a : Grade n, RowExit n (rankSlack d s) a.val i.val := by
    rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with hi | hi
    · exact ⟨0, Or.inl ⟨rfl,hi⟩⟩
    · obtain ⟨a, ha⟩ := exit_before walk le_rfl hi
      exact ⟨⟨a,Nat.lt_succ_of_le ha.bound⟩,ha⟩
  choose c hc using ex
  refine ⟨c, ⟨hs, ?_⟩, ?_, ?_⟩
  · intro i
    apply (rankSlack_nonneg d s _ _).mp
    rcases hc i with ⟨hx,hy⟩ | ⟨_,_,_,hstep⟩
    · rw [hx,hy,rankSlack_finish hd]
    · exact hstep.1.1
  · exact fun i j hij => (hc i).antitone (hc j) hij
  · intro i
    obtain ⟨a,ha,he,hct⟩ := (hc i).anchor
    let j : Grade n := ⟨a,ha.trans_lt i.isLt⟩
    have eq : c j = c i := Fin.ext (le_antisymm
      (he.antitone (hc j) le_rfl) ((hc j).antitone he le_rfl))
    exact ⟨j,eq,by rw [eq]; exact hct⟩

end BDR


namespace BDR.OrderedGrid.Grid

variable {N n h r : ℕ} {d : Fin n → ℕ} {s : Finset (Fin n)} {G : Grid N h r}
    {f : ℕ → ℕ} {R S : Finset ℕ} {isX : ℕ → Bool} {x y : ℕ → ℕ → ℕ}

private theorem TokenData.contact_between (T : G.TokenData n f R S isX)
    {i j : ℕ} {u : ℕ → ℕ} (hi : i < h) (hj : 0 < j) (hr : j+1 < r)
    (hu : ∀ a, a < r → G.low n isX i a 1 ≤ u a ∧ u a ≤ G.high n isX i a 1) :
    u (j-1) < u j ∧ u j < u (j+1) ∨ u (j+1) < u j ∧ u j < u (j-1) := by
  have ha := hu (j-1) (by omega)
  have hb := hu j (by omega)
  have hc := hu (j+1) hr
  have hab := T.separated i (j-1) 1 j 1 hi Nat.zero_lt_one Nat.zero_lt_one (by omega) (by omega)
  have hbc := T.separated i j 1 (j+1) 1 hi Nat.zero_lt_one Nat.zero_lt_one le_rfl hr
  cases e : isX i with
  | true =>
    exact Or.inr ⟨hc.2.trans_lt ((hbc.1 e).trans_le hb.1),
      hb.2.trans_lt ((hab.1 e).trans_le ha.1)⟩
  | false =>
    exact Or.inl ⟨ha.2.trans_lt ((hab.2 e).trans_le hb.1),
      hb.2.trans_lt ((hbc.2 e).trans_le hc.1)⟩

/-- Applying the count property to each of the two contact coordinates. -/
theorem ContactData.brackets (C : G.ContactData n f R S isX x y)
    (rows : ∀ b ≤ n, ∃ a ≤ n, 0 ≤ rankSlack d s a b)
    (cols : ∀ a ≤ n, ∃ b ≤ n, 0 ≤ rankSlack d s a b)
    (hR : R.val.map f = s.val.map d) (hS : S.val.map f = sᶜ.val.map d)
    (contacts : ∀ i j, i+1 < h → j < r → GreedyContact n (rankSlack d s) (x i j) (y i j)) :
    Brackets h r f R S x y := by
  constructor
  · intro i j hi hj hr
    rw [hR]
    exact (contacts i j hi (by omega)).bracket_first (contacts i (j-1) hi (by omega))
      (contacts i (j+1) hi hr)
      (C.tokens.contact_between (i := i) (u := x i) (by omega) hj hr
        (fun a ha => C.first i a hi ha)) rows
  · intro i j hi hj hr
    rw [hS]
    exact (contacts i j hi (by omega)).bracket_second (contacts i (j-1) hi (by omega))
      (contacts i (j+1) hi hr)
      (C.tokens.contact_between (u := y i) hi hj hr (fun a ha => C.second i a hi ha)) cols

/-- Under transposition the same path supplies both count bounds with the
two coordinates interchanged. No greedy property of its reversal is needed. -/
theorem ContactData.brackets_swap (C : G.ContactData n f R S isX x y)
    (rows : ∀ b ≤ n, ∃ a ≤ n, 0 ≤ rankSlack d s a b)
    (cols : ∀ a ≤ n, ∃ b ≤ n, 0 ≤ rankSlack d s a b)
    (hR : R.val.map f = sᶜ.val.map d) (hS : S.val.map f = s.val.map d)
    (contacts : ∀ i j, i+1 < h → j < r → GreedyContact n (rankSlack d s) (y i j) (x i j)) :
    Brackets h r f R S x y := by
  constructor
  · intro i j hi hj hr
    rw [hR]
    exact (contacts i j hi (by omega)).bracket_second (contacts i (j-1) hi (by omega))
      (contacts i (j+1) hi hr)
      (C.tokens.contact_between (i := i) (u := x i) (by omega) hj hr
        (fun a ha => C.first i a hi ha)) cols
  · intro i j hi hj hr
    rw [hS]
    exact (contacts i j hi (by omega)).bracket_first (contacts i (j-1) hi (by omega))
      (contacts i (j+1) hi hr)
      (C.tokens.contact_between (u := y i) hi hj hr (fun a ha => C.second i a hi ha)) rows

end BDR.OrderedGrid.Grid

