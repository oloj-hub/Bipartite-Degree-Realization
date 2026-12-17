import BDR.TokenWindows
import BDR.GridSupply
import BDR.Flanks
import Mathlib.Data.Multiset.Powerset

/-!
# The maximizing split and the ordered grid

The comparison path stays fixed during an exchange. Its points cover
each row, so any split certified by that path passes the row tests.
This lets us maximize over the splits before choosing the path.
-/

open Finset

namespace BDR.Exchange

/-- The two side sums agree and every rank has an admissible cutoff. -/
def RowFeasible (n : ℕ) (M : ℤ) (R S : Multiset ℕ) : Prop :=
  (R.sum : ℤ) = M ∧ (S.sum : ℤ) = M ∧
  ∀ y ≤ n, ∃ x ≤ n, 0 ≤ slack M R S x y

/-- The maximum is over all partitions of the same input multiset. -/
structure Maximizing (n : ℕ) (M : ℤ) (R S : Multiset ℕ) : Prop where
  rows : RowFeasible n M R S
  maximal : ∀ A B, A + B = R + S → RowFeasible n M A B →
    potential n A B ≤ potential n R S

variable {n : ℕ} {M : ℤ} {R S : Multiset ℕ}

/-- A maximum exists, since both sides are submultisets of the input. -/
theorem exists_maximizing (h : RowFeasible n M R S) :
    ∃ A B, A + B = R + S ∧ Maximizing n M A B := by
  classical
  let P := (R + S).powerset.toFinset
  let Q := (P ×ˢ P).filter fun p => p.1 + p.2 = R + S ∧ RowFeasible n M p.1 p.2
  have mem (A B : Multiset ℕ) (eq : A + B = R + S) (ok : RowFeasible n M A B) :
      (A,B) ∈ Q := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, eq, ok⟩
    · exact Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
        (eq ▸ Multiset.le_add_right A B))
    · exact Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
        (eq ▸ Multiset.le_add_left B A))
  obtain ⟨⟨A,B⟩, hp, hm⟩ := Q.exists_max_image
    (fun p => potential n p.1 p.2) ⟨(R,S), mem R S rfl h⟩
  obtain ⟨eq,ok⟩ := (mem_filter.mp hp).2
  exact ⟨A,B,eq,ok,fun C D e hc => hm (C,D) (mem C D (e.trans eq) hc)⟩

/-- A partition of degrees can be lifted to a partition of the labeled
occurrences. Repetitions of one degree may be split arbitrarily. -/
theorem split_occurrences {α : Type*} [DecidableEq α]
    (d : α → ℕ) (I : Finset α) (eq : R + S = I.val.map d) :
    ∃ A : Finset α, A ⊆ I ∧ A.val.map d = R ∧ (I \ A).val.map d = S := by
  have h : R ∈ Multiset.powersetCard R.card (I.val.map d) :=
    Multiset.mem_powersetCard.mpr ⟨eq ▸ Multiset.le_add_right R S, rfl⟩
  rw [Multiset.powersetCard_map] at h
  obtain ⟨a, ha, he⟩ := Multiset.mem_map.mp h
  have hle := (Multiset.mem_powersetCard.mp ha).1
  let A : Finset α := ⟨a, Multiset.nodup_of_le hle I.nodup⟩
  refine ⟨A, Finset.val_le_iff.mp hle, he, ?_⟩
  apply add_left_cancel (a := R)
  rw [eq, ← he, sdiff_val, ← Multiset.map_add, add_comm]
  exact congrArg (Multiset.map d) (Multiset.sub_add_cancel hle)

theorem excess_val_map {α : Type*} (d : α → ℕ) (s : Finset α) (z : ℕ) :
    excess (s.val.map d) z = ((∑ i ∈ s, (d i - z) : ℕ) : ℤ) := by
  rw [Nat.cast_sum, excess, Multiset.map_map]
  rfl

/-- A realization supplies the initial feasible split, and hence a
maximizing split on the actual vertices of the input sequence. -/
theorem exists_maximizing_split {d : Fin n → ℕ} (h : Realizable d) :
    ∃ t : Finset (Fin n), Maximizing n ((∑ i ∈ t, d i : ℕ) : ℤ)
        (t.val.map d) (tᶜ.val.map d) := by
  obtain ⟨s, sums, rows⟩ := h.row_admissible
  have ok : RowFeasible n ((∑ i ∈ s, d i : ℕ) : ℤ) (s.val.map d) (sᶜ.val.map d) := by
    refine ⟨rfl, congrArg Nat.cast sums.symm, ?_⟩
    intro y hy
    obtain ⟨x, hx, hxy⟩ := rows y hy
    refine ⟨x, hx, ?_⟩
    rw [slack, excess_val_map, excess_val_map, ← Nat.cast_mul]
    unfold BDR.excess at hxy
    omega
  obtain ⟨A,B,eq,hm⟩ := exists_maximizing ok
  have total : s.val + sᶜ.val = (univ : Finset (Fin n)).val := by
    rw [show sᶜ = univ \ s by rfl, sdiff_val, add_comm]
    exact Multiset.sub_add_cancel (Finset.val_le_iff.mpr (subset_univ s))
  rw [← Multiset.map_add, total] at eq
  obtain ⟨t,_,ht,ht'⟩ := split_occurrences d univ eq
  refine ⟨t, ?_⟩
  have htM : ((∑ i ∈ t, d i : ℕ) : ℤ) = ((∑ i ∈ s, d i : ℕ) : ℤ) := by
    change ((t.val.map d).sum : ℤ) = _
    rw [ht]
    exact hm.rows.1
  rw [htM, ht, show tᶜ = univ \ t by rfl, ht']
  exact hm

/-- Every comparison on the given path holds, and every rank occurs. -/
structure Certified {ι : Type*} (n : ℕ) (M : ℤ) (R S : Multiset ℕ)
    (x y : ι → ℕ) : Prop where
  valid : Feasible M x y R S
  covers : ∀ j ≤ n, ∃ i, x i ≤ n ∧ y i = j

theorem Maximizing.on_path {ι : Type*} {x y : ι → ℕ}
    (h : Maximizing n M R S) (path : Certified n M R S x y)
    (A B : Multiset ℕ) (eq : A + B = R + S) (ok : Feasible M x y A B) :
    potential n A B ≤ potential n R S := by
  apply h.maximal A B eq
  refine ⟨ok.1, ok.2.1, ?_⟩
  intro j hj
  obtain ⟨i, hx, rfl⟩ := path.covers j hj
  exact ⟨x i, hx, ok.2.2 i⟩

end BDR.Exchange

namespace BDR.OrderedGrid.Grid

open Exchange

variable {N n h r : ℕ} {M : ℤ} {G : Grid N h r}
  {d : ℕ → ℕ} {R S : Finset ℕ} {isX : ℕ → Bool} {f g : ℕ → ℕ → ℕ}
  {ι : Type*} [LinearOrder ι] {x y : ι → ℕ}
  {X Y : Window} {i a s b t : ℕ}

/-- The first grade at an interface is the first coordinate of the
contact, including at interfaces whose earlier row lies on Y. -/
structure OnPath (h r : ℕ) (f g : ℕ → ℕ → ℕ) (x y : ι → ℕ) : Prop where
  dec : Antitone x
  inc : Monotone y
  visit : ∀ i j, i+1 < h → j < r → ∃ u, x u = f i j ∧ y u = g i j

private theorem atX_grades (hx : isX i = true) (p : G.AtX n i a s X) :
    X.lo = G.low n isX i a s ∧ X.hi = G.high n isX i a s := by
  simpa [AtX, low, high, hx] using p

private theorem atY_grades (n : ℕ) (hy : isX i = false) (p : G.AtY i a s Y) :
    Y.lo = G.low n isX i a s ∧ Y.hi = G.high n isX i a s := by
  simpa [AtY, low, high, hy] using p

/-- X precedes Y. The separating track supplies corner A. To get
corner B use the track immediately after the X window on the preceding
interface. -/
theorem ContactData.flanksXY (C : G.ContactData n d R S isX f g)
    (path : OnPath h r f g x y) (hi : i+3 < h)
    (hs : 0 < s) (ht : 0 < t) (gap : b+t+1 ≤ a) (hr : a+s+3 ≤ r)
    (hx : isX (i+1) = true) (px : G.AtX n (i+1) a s X) (py : G.AtY (i+2) b t Y) :
    Flanked X Y x y := by
  have hy : isX (i+2) = false := by
    have hne := C.tokens.alt (i+1) (by omega)
    cases e : isX (i+2) <;> simp_all
  have hy' : isX i = false := by
    have hne := C.tokens.alt i (by omega)
    cases e : isX i <;> simp_all
  obtain ⟨xl,xh⟩ := atX_grades hx px
  obtain ⟨yl,yh⟩ := atY_grades n hy py
  refine ⟨path.dec, path.inc, ?_, ?_⟩
  · obtain ⟨u, hu, hv⟩ := path.visit (i+1) (b+t) (by omega) (by omega)
    refine ⟨u, ?_⟩
    rw [hu, hv, xh, yh]
    have h₁ := (C.first (i+1) (b+t) (by omega) (by omega)).1
    have h₂ := (C.second (i+1) (b+t) (by omega) (by omega)).1
    have h₃ := (C.tokens.separated (i+1) (b+t) 1 a s (by omega)
      (by omega) hs gap (by omega)).1 hx
    have h₄ := (C.tokens.separated (i+2) b t (b+t) 1 (by omega)
      ht (by omega) le_rfl (by omega)).2 hy
    exact ⟨h₃.le.trans h₁, h₄.le.trans h₂⟩
  · obtain ⟨u, hu, hv⟩ := path.visit i (a+s) (by omega) (by omega)
    refine ⟨u, ?_⟩
    rw [hu, hv, xl, yl]
    have h₁ := (C.first i (a+s) (by omega) (by omega)).2
    have h₂ := (C.second i (a+s) (by omega) (by omega)).2
    have h₃ := (C.later i (a+s) 1 b t (by omega)
      (by omega) ht (by omega) (by omega)).2 hy'
    have h₄ := (C.tokens.separated (i+1) a s (a+s) 1 (by omega)
      hs (by omega) le_rfl (by omega)).1 hx
    exact ⟨h₁.trans h₃.le, h₂.trans h₄.le⟩

/-- Y precedes X. The separating track supplies corner B. For corner
A use the track just before the X window on the following interface. -/
theorem ContactData.flanksYX (C : G.ContactData n d R S isX f g)
    (path : OnPath h r f g x y) (hi : i+3 < h)
    (hs : 0 < s) (ht : 0 < t) (hb : 3 ≤ b) (gap : b+t+1 ≤ a) (hr : a+s+3 ≤ r)
    (hy : isX (i+1) = false) (py : G.AtY (i+1) a s Y) (px : G.AtX n (i+2) b t X) :
    Flanked X Y x y := by
  have hx : isX (i+2) = true := by
    have hne := C.tokens.alt (i+1) (by omega)
    cases e : isX (i+2) <;> simp_all
  obtain ⟨xl,xh⟩ := atX_grades hx px
  obtain ⟨yl,yh⟩ := atY_grades n hy py
  refine ⟨path.dec, path.inc, ?_, ?_⟩
  · obtain ⟨u, hu, hv⟩ := path.visit (i+2) (b-1) (by omega) (by omega)
    refine ⟨u, ?_⟩
    rw [hu, hv, xh, yh]
    have h₁ := (C.first (i+2) (b-1) (by omega) (by omega)).1
    have h₂ := (C.second (i+2) (b-1) (by omega) (by omega)).1
    have h₃ := (C.tokens.separated (i+2) (b-1) 1 b t (by omega)
      (by omega) ht (by omega) (by omega)).1 hx
    have h₄ := (C.later (i+1) a s (b-1) 1 (by omega)
      hs (by omega) (by omega) (by omega)).2 hy
    exact ⟨h₃.le.trans h₁, h₄.le.trans h₂⟩
  · obtain ⟨u, hu, hv⟩ := path.visit (i+1) (b+t) (by omega) (by omega)
    refine ⟨u, ?_⟩
    rw [hu, hv, xl, yl]
    have h₁ := (C.first (i+1) (b+t) (by omega) (by omega)).2
    have h₂ := (C.second (i+1) (b+t) (by omega) (by omega)).2
    have h₃ := (C.tokens.separated (i+1) (b+t) 1 a s (by omega)
      (by omega) hs gap (by omega)).2 hy
    have h₄ := (C.tokens.separated (i+2) b t (b+t) 1 (by omega)
      ht (by omega) le_rfl (by omega)).1 hx
    exact ⟨h₁.trans h₃.le, h₂.trans h₄.le⟩

end BDR.OrderedGrid.Grid

namespace BDR.Exchange

open Relation OrderedGrid.Grid

variable {n : ℕ} {T : ℕ → ℕ → ℤ} {M : ℤ} {R S : Multiset ℕ}

/-- All reachable points of the greedy walk inside the square. -/
def Visited (n : ℕ) (T : ℕ → ℕ → ℤ) :=
  { p : ℕ × ℕ // p.2 ≤ n ∧ ∃ b,
    ReflTransGen (greedyStep n T) ((n,0),true) (p,b) }

namespace Visited

def col (p : Visited n T) := p.val.1
def row (p : Visited n T) := p.val.2

private theorem prefix_ok {q : (ℕ × ℕ) × Bool}
    (h : ReflTransGen (greedyStep n T) ((n,0),true) q)
    (start : 0 ≤ T n 0) : q.1.1 ≤ n ∧ 0 ≤ T q.1.1 q.1.2 := by
  induction h with
  | refl => exact ⟨le_rfl, start⟩
  | tail _ hs ih =>
    refine ⟨?_, hs.1.2.1⟩
    rcases hs.1.2.2 with e | e <;> omega

private theorem comparable (p q : Visited n T) :
    (p.col ≤ q.col ∧ q.row ≤ p.row) ∨ (q.col ≤ p.col ∧ p.row ≤ q.row) := by
  obtain ⟨hp, _, sp⟩ := p.property
  obtain ⟨hq, _, sq⟩ := q.property
  exact greedy_prefixes_comparable sp hp sq hq

/-- A step increases the row or decreases the column, so row minus
column determines the point along the greedy path. -/
def index (p : Visited n T) : ℤ := (p.row : ℤ) - p.col

private theorem index_inj : Function.Injective (@index n T) := by
  intro p q eq
  have h := comparable p q
  unfold index row col at *
  apply Subtype.ext
  exact Prod.ext (by omega) (by omega)

noncomputable instance : LinearOrder (Visited n T) :=
  LinearOrder.lift' index index_inj

theorem col_antitone : Antitone (@col n T) := by
  intro p q h
  change index p ≤ index q at h
  unfold index at h
  have := comparable p q
  omega

theorem row_monotone : Monotone (@row n T) := by
  intro p q h
  change index p ≤ index q at h
  unfold index at h
  have := comparable p q
  omega

private theorem prefix_hits {q : (ℕ × ℕ) × Bool}
    (h : ReflTransGen (greedyStep n T) ((n,0),true) q)
    (start : 0 ≤ T n 0) :
    ∀ j ≤ q.1.2, ∃ a ≤ n, ∃ b,
      ReflTransGen (greedyStep n T) ((n,0),true) ((a,j),b) := by
  induction h with
  | refl =>
    intro j hj
    have e : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact ⟨n, le_rfl, true, .refl⟩
  | @tail p q hp hs ih =>
    intro j hj
    by_cases hprev : j ≤ p.1.2
    · exact ih j hprev
    have he : j = q.1.2 := by rcases hs.1.2.2 with e | e <;> omega
    subst j
    exact ⟨q.1.1, (prefix_ok (hp.tail hs) start).1, q.2, hp.tail hs⟩

theorem certified {b : Bool}
    (walk : ReflTransGen (greedyStep n (slack M R S)) ((n,0),true) ((0,n),b))
    (start : 0 ≤ slack M R S n 0) (hs : (R.sum : ℤ) = M) (ht : (S.sum : ℤ) = M) :
    Certified n M R S (@col n (slack M R S)) row := by
  refine ⟨⟨hs, ht, ?_⟩, ?_⟩
  · intro p
    obtain ⟨_, hp⟩ := p.property.2
    exact (prefix_ok hp start).2
  · intro j hj
    obtain ⟨a, ha, b', hb⟩ := prefix_hits walk start j hj
    exact ⟨⟨(a,j),hj,b',hb⟩,ha,rfl⟩

theorem contact_path {b : Bool} {h r : ℕ} {f g : ℕ → ℕ → ℕ}
    (walk : ReflTransGen (greedyStep n T) ((n,0),true) ((0,n),b))
    (contacts : ∀ i j, i+1 < h → j < r → GreedyContact n T (f i j) (g i j)) :
    OnPath h r f g (@col n T) row := by
  refine ⟨col_antitone, row_monotone, ?_⟩
  intro i j hi hj
  have hc := contacts i j hi hj
  have hr := hc.bounds.2
  have reach : ∃ e, ReflTransGen (greedyStep n T) ((n,0),true) ((f i j,g i j),e) := by
    rcases hc with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨b',_,hp,_⟩
    · rw [hx,hy]
      exact ⟨true, .refl⟩
    · rw [hx,hy]
      exact ⟨b, walk⟩
    · exact ⟨b', hp⟩
  exact ⟨⟨(f i j,g i j),hr,reach⟩,rfl,rfl⟩

end Visited

theorem Maximizing.toRows {d : Fin n → ℕ} {s : Finset (Fin n)}
    (hm : Maximizing n M (s.val.map d) (sᶜ.val.map d)) :
    (∑ i ∈ s, d i) = (∑ i ∈ sᶜ, d i) ∧
    ∀ y : ℕ, y ≤ n → ∃ x : ℕ, x ≤ n ∧
      x * y + BDR.excess d s x + BDR.excess d sᶜ y ≤ ∑ i ∈ s, d i := by
  have hs : ((∑ i ∈ s, d i : ℕ) : ℤ) = M := hm.rows.1
  have ht : ((∑ i ∈ sᶜ, d i : ℕ) : ℤ) = M := hm.rows.2.1
  refine ⟨by omega, ?_⟩
  intro j hj
  obtain ⟨a, ha, ok⟩ := hm.rows.2.2 j hj
  rw [slack, excess_val_map, excess_val_map, ← Nat.cast_mul] at ok
  exact ⟨a, ha, by unfold BDR.excess; omega⟩

end BDR.Exchange

namespace BDR.Exchange

variable {n : ℕ} {M : ℤ} {A B : Multiset ℕ} {ι : Type*} {x y : ι → ℕ}

/-- The maximum against all exchanges retaining this particular path. -/
structure BestAlong (n : ℕ) (M : ℤ) (A B : Multiset ℕ) (x y : ι → ℕ) : Prop where
  ok : Feasible M x y A B
  best : ∀ U V, U + V = A + B → Feasible M x y U V →
    potential n U V ≤ potential n A B

theorem potential_comm (n : ℕ) (A B : Multiset ℕ) : potential n A B = potential n B A := by
  unfold potential
  exact sum_congr rfl (fun _ _ => abs_sub_comm _ _)

theorem Feasible.transpose (p : Feasible M x y A B) : Feasible M y x B A := by
  refine ⟨p.2.1, p.1, ?_⟩
  intro i
  have h := p.2.2 i
  unfold slack at h ⊢
  rw [mul_comm (y i : ℤ)]
  omega

theorem BestAlong.transpose (p : BestAlong n M A B x y) :
    BestAlong n M B A (fun i : OrderDual ι => y i) (fun i => x i) := by
  refine ⟨p.ok.transpose, ?_⟩
  intro U V eq ok
  rw [potential_comm n U V, potential_comm n B A]
  exact p.best V U (by rw [add_comm V U, eq, add_comm]) (Feasible.transpose ok)

theorem BestAlong.contradiction [LinearOrder ι] (p : BestAlong n M A B x y)
    {X Y : Window} (hX : X.favors A B) (hY : Y.favors B A)
    (hx : X.hi ≤ n) (hy : Y.hi ≤ n) (hsep : Y.hi < X.lo)
    (path : Flanked X Y x y)
    (xl : X.lower ≤ A) (xu : X.upper ≤ B) (yu : Y.upper ≤ A) (yl : Y.lower ≤ B)
    (eq : X.gain = Y.gain) (pos : 0 < X.gain) : False := by
  obtain ⟨U,V,rfl,rfl⟩ := decompose_windows xl xu yu yl hsep
  exact no_equal_swaps hx hy hsep.le path p.ok p.best hX hY eq pos

end BDR.Exchange

namespace BDR.OrderedGrid.Grid

open Exchange

variable {N n h r : ℕ} {M : ℤ} {G : Grid N h r}
  {d : ℕ → ℕ} {R S : Finset ℕ} {isX : ℕ → Bool} {f g : ℕ → ℕ → ℕ}
  {ι : Type*} [LinearOrder ι] {x y : ι → ℕ}
  {X Y : Window} {i j a s b t : ℕ}

/-- Reversing traversal and interchanging the coordinates preserves
the direction of the comparison path. -/
theorem OnPath.transpose (path : OnPath h r f g x y) :
    OnPath h r g f (fun i : OrderDual ι => y i) (fun i => x i) := by
  refine ⟨fun _ _ h => path.inc h, fun _ _ h => path.dec h, ?_⟩
  intro i j hi hj
  obtain ⟨u,hx,hy⟩ := path.visit i j hi hj
  exact ⟨u,hy,hx⟩

private theorem ContactData.finish (C : G.ContactData n d R S isX f g)
    (B : Brackets h r d R S f g)
    (p : BestAlong n M (R.val.map d) (S.val.map d) x y)
    (hi : i+2 < h) (hj : j+2 < h)
    (ha : 3 ≤ a) (hs : 0 < s) (hr : a+s+3 ≤ r)
    (hb : 3 ≤ b) (ht : 0 < t) (hr' : b+t+3 ≤ r)
    (hx : isX (i+1) = true) (hy : isX (j+1) = false)
    (px : G.AtX n (i+1) a s X) (py : G.AtY (j+1) b t Y)
    (path : Flanked X Y x y)
    (eq : X.gain = Y.gain) (pos : 0 < X.gain)
    (xl : X.lower ≤ R.val.map d) (xu : X.upper ≤ S.val.map d)
    (yu : Y.upper ≤ R.val.map d) (yl : Y.lower ≤ S.val.map d) : False := by
  obtain ⟨xlo,xhi⟩ := atX_grades hx px
  obtain ⟨ylo,yhi⟩ := atY_grades n hy py
  have hsep : Y.hi < X.lo := by
    rw [yhi, xlo]
    exact C.across (i+1) (j+1) a s b t (by omega) (by omega) hx hy
      hs ht (by omega) (by omega)
  have nx : X.hi ≤ n := px.2.trans_le (Nat.sub_le _ _)
  have ny : Y.hi ≤ n := by
    have := (C.tokens.bounds (j+1) b t (by omega) ht (by omega)).2
    rw [py.2]
    omega
  refine p.contradiction ?_ ?_ nx ny hsep path xl xu yu yl eq pos
  · intro z lo top
    rw [xlo] at lo
    rw [xhi] at top
    exact (C.sign B i a s z hi ha hs hr lo.le top).1 hx
  · intro z lo top
    rw [ylo] at lo
    rw [yhi] at top
    exact (C.sign B j b t z hj hb ht hr' lo.le top).2 hy

/-- The contact order identifies the two flanking corners in either
orientation. The count estimates then force a potential improvement. -/
theorem ContactData.no_grid_on_path (C : G.ContactData n d R S isX f g)
    (B : Brackets h r d R S f g) (path : OnPath h r f g x y)
    (p : BestAlong n M (R.val.map d) (S.val.map d) x y)
    (hN : 2 ≤ N) (rows : H N ≤ h) (cols : tracks N ≤ r) : False := by
  have gains := G.equal_gains (C.supply B) hN rows cols
  obtain ⟨i,a,s,b,t,X,Y,hi,hs,ht,hb,gap,hr,hw,eq,pos,xl,xu,yu,yl⟩ :=
    G.exchange_windows C.tokens gains
  have alt := C.tokens.alt (i+1) (by omega)
  rcases hw with ⟨hx,px,py⟩ | ⟨hy,py,px⟩
  · have hy : isX (i+2) = false := by
      cases e : isX (i+2) <;> simp_all
    have hp := C.flanksXY path hi hs ht gap hr hx px py
    exact C.finish (i := i) (j := i+1) B p (by omega) hi (by omega) hs hr
      hb ht (by omega) hx hy px py hp eq pos xl xu yu yl
  · have hx : isX (i+2) = true := by
      cases e : isX (i+2) <;> simp_all
    have hp := C.flanksYX path hi hs ht hb gap hr hy py px
    exact C.finish (i := i+1) (j := i) B p hi (by omega) hb ht (by omega)
      (by omega) hs hr hx hy px py hp eq pos xl xu yu yl

end BDR.OrderedGrid.Grid

namespace BDR.Exchange

open Relation

variable {n : ℕ} {M : ℤ} {d : Fin n → ℕ} {s : Finset (Fin n)}

theorem Maximizing.slack_eq (hm : Maximizing n M (s.val.map d) (sᶜ.val.map d)) :
    slack M (s.val.map d) (sᶜ.val.map d) = rankSlack d s := by
  have hs : ((∑ i ∈ s, d i : ℕ) : ℤ) = M := hm.rows.1
  funext x y
  rw [slack, rankSlack, ← hs, excess_val_map, excess_val_map, Nat.cast_mul]
  rfl

/-- A maximizing split admits a greedy path. Its set of visited points
is linearly ordered, contains all turns and still certifies the split. -/
theorem Maximizing.greedy (hm : Maximizing n M (s.val.map d) (sᶜ.val.map d))
    (hd : ∀ v, d v < n) :
    (∀ y ≤ n, ∃ x ≤ n, 0 ≤ rankSlack d s x y) ∧
    (∀ x ≤ n, ∃ y ≤ n, 0 ≤ rankSlack d s x y) ∧
    (∃ e, ReflTransGen (greedyStep n (rankSlack d s)) ((n,0),true) ((0,n),e)) ∧
    BestAlong n M (s.val.map d) (sᶜ.val.map d)
      (@Visited.col n (rankSlack d s)) Visited.row := by
  obtain ⟨hs, rows⟩ := hm.toRows
  obtain ⟨_, b, walk⟩ := rankChoice_of_rows hd hs rows
  have start := (rankSlack_start hd hs).ge
  have steps : ReflTransGen (admissibleStep (rankSlack d s)) (n,0) (0,n) :=
    walk.lift Prod.fst (fun _ _ hs => hs.1)
  obtain ⟨hr,hc⟩ := staircase_rows_columns start steps
  refine ⟨hr,hc,⟨b,walk⟩,?_⟩
  rw [← hm.slack_eq] at walk start ⊢
  have path := Visited.certified walk start hm.rows.1 hm.rows.2.1
  exact ⟨path.valid,hm.on_path path⟩

end BDR.Exchange

namespace BDR.OrderedGrid.Grid

open Exchange

variable {N n h r : ℕ} {M : ℤ} {G : Grid N h r}
    {d : Fin n → ℕ} {s : Finset (Fin n)}
    {f : ℕ → ℕ} {R S : Finset ℕ} {isX : ℕ → Bool} {x y : ℕ → ℕ → ℕ}

/-- A greedy witness of the maximizing split cannot have a grid of the
specified size in the orientation where the upper row supplies R. -/
theorem ContactData.no_grid (C : G.ContactData n f R S isX x y)
    (hd : ∀ v, d v < n)
    (hm : Maximizing n M (s.val.map d) (sᶜ.val.map d))
    (hR : R.val.map f = s.val.map d) (hS : S.val.map f = sᶜ.val.map d)
    (contacts : ∀ i j, i+1 < h → j < r → GreedyContact n (rankSlack d s) (x i j) (y i j))
    (hN : 2 ≤ N) (nrows : H N ≤ h) (ntracks : tracks N ≤ r) : False := by
  obtain ⟨rows,cols,⟨_,walk⟩,best⟩ := hm.greedy hd
  have B := C.brackets rows cols hR hS contacts
  have path := Visited.contact_path walk contacts
  exact C.no_grid_on_path B path (by rw [hR,hS]; exact best) hN nrows ntracks

/-- For the opposite orientation reverse the old path and transpose it.
This uses the same turns and never assumes the reversal is greedy. -/
theorem ContactData.no_grid_transpose (C : G.ContactData n f R S isX x y)
    (hd : ∀ v, d v < n)
    (hm : Maximizing n M (s.val.map d) (sᶜ.val.map d))
    (hR : R.val.map f = sᶜ.val.map d) (hS : S.val.map f = s.val.map d)
    (contacts : ∀ i j, i+1 < h → j < r → GreedyContact n (rankSlack d s) (y i j) (x i j))
    (hN : 2 ≤ N) (nrows : H N ≤ h) (ntracks : tracks N ≤ r) : False := by
  obtain ⟨rows,cols,⟨_,walk⟩,best⟩ := hm.greedy hd
  have B := C.brackets_swap rows cols hR hS contacts
  have path := (Visited.contact_path walk contacts).transpose
  exact C.no_grid_on_path B path (by rw [hR,hS]; exact best.transpose) hN nrows ntracks

end BDR.OrderedGrid.Grid

