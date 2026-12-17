import BDR.Bounds
import BDR.EqualSums
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Multiscale selection of ordered windows

Rows and tracks are numbered from zero. A window is specified by the first
track and the number of tracks. Thus the window `a, s` is `[a, a+s)`.
The four rows in a test start at `i`, so the chosen interior rows are
`i+1` and `i+2`. All inequalities with threshold `p/k` use exact
cross multiplication to avoid rounding down a positive token requirement.
-/

namespace BDR.OrderedGrid

/-- Widths of nonempty windows in an array of `h` rows and `r` tracks.
The value outside the array is irrelevant. -/
structure Widths (n h r : ℕ) (w : ℕ → ℕ → ℕ → ℕ) : Prop where
  bounds : ∀ i a s, i < h → 0 < s → a + s ≤ r → 0 < w i a s ∧ w i a s ≤ n
  mono : ∀ i a s b t, i < h → 0 < t → a ≤ b → b + t ≤ a + s →
    a + s ≤ r → w i b t ≤ w i a s

/-- The two child intervals have length `L j` and start two tracks
inside the two halves of a parent of length `L (j+1)`. -/
def Tests (w : ℕ → ℕ → ℕ → ℕ) (k i a j : ℕ) : Prop :=
  let m := w (i + 1) a (L (j+1))
  let p := w (i + 2) a (L (j+1))
  p ≤ k * w i (a+2) (L j) ∧
  p ≤ k * w (i+2) (a+L j+6) (L j) ∧
  m ≤ k * w (i+1) (a+2) (L j) ∧
  m ≤ k * w (i+3) (a+L j+6) (L j)

variable {n h r k : ℕ} {w : ℕ → ℕ → ℕ → ℕ}

private theorem length_pos (j : ℕ) : 0 < L j := by
  cases j with
  | zero => simp
  | succ j => rw [L_succ]; omega

private theorem drop {x y m p : ℕ} (hx : k*x < m) (hy : y ≤ p) (hp : 0 < p) :
    k*(x*y) < m*p := by
  rw [← Nat.mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hy) (Nat.mul_lt_mul_of_pos_right hx hp)

/-- If a node's product is smaller than `k^d`, the remaining `d`
levels suffice to pass all four tests inside that node. -/
theorem descent (W : Widths n h r w) (d i a : ℕ)
    (lo : d ≤ i) (hi : i+3+d < h) (right : a + L d ≤ r)
    (small : w (i+1) a (L d) * w (i+2) a (L d) < k^d) :
    ∃ i' b j, i'+3 < h ∧ a ≤ b ∧ b + L (j+1) ≤ a + L d ∧ Tests w k i' b j := by
  induction d generalizing i a with
  | zero =>
    have m := (W.bounds (i+1) a _ (by omega) (length_pos 0) right).1
    have p := (W.bounds (i+2) a _ (by omega) (length_pos 0) right).1
    have := Nat.mul_pos m p
    rw [Nat.pow_zero] at small
    omega
  | succ j ih =>
    have size := L_succ j
    have m := (W.bounds (i+1) a _ (by omega) (length_pos (j+1)) right).1
    have p := (W.bounds (i+2) a _ (by omega) (length_pos (j+1)) right).1
    have step (l b : ℕ) (l₀ : j ≤ l) (l₁ : l+3+j < h) (b₀ : a ≤ b)
        (b₁ : b+L j ≤ a+L (j+1))
        (dec : k * (w (l+1) b (L j) * w (l+2) b (L j)) <
          w (i+1) a (L (j+1)) * w (i+2) a (L (j+1))) :
        ∃ i' c t, i'+3 < h ∧ a ≤ c ∧ c + L (t+1) ≤ a + L (j+1) ∧ Tests w k i' c t := by
      rw [Nat.pow_succ, Nat.mul_comm (k^j)] at small
      obtain ⟨i', c, t, row, left, finish, tests⟩ :=
        ih l b l₀ l₁ (le_trans b₁ right) (Nat.lt_of_mul_lt_mul_left (lt_trans dec small))
      exact ⟨i', c, t, row, le_trans b₀ left, le_trans finish b₁, tests⟩
    by_cases f₁ : k * w i (a+2) (L j) < w (i+2) a (L (j+1))
    · apply step (i-1) (a+2) (by omega) (by omega) (by omega) (by omega)
      rw [show i-1+1=i by omega, show i-1+2=i+1 by omega,
        Nat.mul_comm (w (i+1) a (L (j+1)))]
      exact drop f₁ (W.mono _ a _ _ _ (by omega) (length_pos j) (by omega) (by omega) right) m
    by_cases f₂ : k * w (i+2) (a+L j+6) (L j) < w (i+2) a (L (j+1))
    · apply step i (a+L j+6) (by omega) (by omega) (by omega) (by omega)
      rw [Nat.mul_comm (w (i+1) (a+L j+6) (L j)), Nat.mul_comm (w (i+1) a (L (j+1)))]
      exact drop f₂ (W.mono _ a _ _ _ (by omega) (length_pos j) (by omega) (by omega) right) m
    by_cases f₃ : k * w (i+1) (a+2) (L j) < w (i+1) a (L (j+1))
    · apply step i (a+2) (by omega) (by omega) (by omega) (by omega)
      exact drop f₃ (W.mono _ a _ _ _ (by omega) (length_pos j) (by omega) (by omega) right) p
    by_cases f₄ : k * w (i+3) (a+L j+6) (L j) < w (i+1) a (L (j+1))
    · apply step (i+1) (a+L j+6) (by omega) (by omega) (by omega) (by omega)
      rw [Nat.mul_comm (w (i+1+1) (a+L j+6) (L j))]
      exact drop f₄ (W.mono _ a _ _ _ (by omega) (length_pos j) (by omega) (by omega) right) p
    exact ⟨i,a,j,by omega,le_rfl,le_rfl,le_of_not_gt f₁,le_of_not_gt f₂,
      le_of_not_gt f₃,le_of_not_gt f₄⟩

/-- Ordered pigeonhole principle. The increasing embedding retains the
original order, which will separate the two lists in track order. -/
private theorem ordered_fiber {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    {m N : ℕ} (f : Fin N → β) (count : Fintype.card β * m ≤ N) :
    ∃ z, ∃ e : Fin m ↪o Fin N, ∀ t, f (e t) = z := by
  obtain ⟨z, hz⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (show Fintype.card β * m ≤ Fintype.card (Fin N) by simpa)
  let S := Finset.univ.filter (fun t => f t = z)
  have le : m ≤ S.card := hz
  refine ⟨z, (Fin.castLEOrderEmb le).trans (S.orderEmbOfFin rfl), ?_⟩
  intro t
  exact (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl (Fin.castLE le t))).2

private theorem dyadic {x b : ℕ} (pos : 0 < x) (log : Nat.log 2 x = b) :
    2^b ≤ x ∧ x < 2 * 2^b := by
  subst b
  refine ⟨Nat.pow_log_le_self _ (by omega), ?_⟩
  simpa only [Nat.pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) x

/-- A family of `4*k` ordered windows satisfying the four tests on a
common pair of rows, with their two widths in common dyadic ranges. -/
structure Selected (w : ℕ → ℕ → ℕ → ℕ) (k h r i m p : ℕ)
    (a j : Fin (4*k) → ℕ) : Prop where
  interior : i+3 < h
  positive : 0 < m ∧ 0 < p
  margin : ∀ t, 3 ≤ a t ∧ a t + L (j t+1) + 3 ≤ r
  separated : ∀ t u, t < u → a t + L (j t+1) + 1 ≤ a u
  tests : ∀ t, Tests w k i (a t) (j t)
  upper : ∀ t, m ≤ w (i+1) (a t) (L (j t+1)) ∧ w (i+1) (a t) (L (j t+1)) < 2*m
  lower : ∀ t, p ≤ w (i+2) (a t) (L (j t+1)) ∧ w (i+2) (a t) (L (j t+1)) < 2*p

/-- Quantitative selection for any base `k` and any depth `d` with
`k^d > n^2`. There are `4*k` roots per possible row and pair of bins. -/
theorem find_windows_of (W : Widths n h r w) (d : ℕ) (kp : 0 < k)
    (size : n^2 < k^d) (rows : 2*d+4 ≤ h)
    (enough : 6 + (4*k*(2*d+4)*(Nat.log 2 n + 1)^2)*(L d+1) ≤ r) :
    ∃ i m p a j, Selected w k h r i m p a j := by
  let N := 4*k*(2*d+4)*(Nat.log 2 n + 1)^2
  let start := fun t : Fin N => 3 + t.val * (L d+1)
  have fits (t : Fin N) : start t + L d + 3 ≤ r := by
    have h₁ := Nat.mul_le_mul_right (L d+1) t.isLt
    rw [Nat.succ_mul] at h₁
    change 6 + N*(L d+1) ≤ r at enough
    unfold start
    omega
  have spaced {t u : Fin N} (lt : t < u) : start t + L d + 1 ≤ start u := by
    have h₁ := Nat.mul_le_mul_right (L d+1) (show t.val + 1 ≤ u.val from lt)
    rw [Nat.succ_mul] at h₁
    unfold start
    omega
  have W₀ : Widths n (2*d+4) r w := by
    exact ⟨fun i a s hi => W.bounds i a s (lt_of_lt_of_le hi rows),
      fun i a s b t hi => W.mono i a s b t (lt_of_lt_of_le hi rows)⟩
  have root (t : Fin N) :
      ∃ i a j, i+3 < 2*d+4 ∧ start t ≤ a ∧ a + L (j+1) ≤ start t + L d ∧ Tests w k i a j := by
    have end₀ : start t + L d ≤ r := by have := fits t; omega
    apply descent W₀ d d (start t) le_rfl (by omega) end₀
    have m := (W₀.bounds (d+1) _ _ (by omega) (length_pos d) end₀).2
    have p := (W₀.bounds (d+2) _ _ (by omega) (length_pos d) end₀).2
    exact lt_of_le_of_lt (Nat.mul_le_mul m p) (by simpa only [Nat.pow_two] using size)
  choose i a j row left right test using root
  have margin (t : Fin N) : 3 ≤ a t ∧ a t + L (j t + 1) + 3 ≤ r := by
    have h₁ := left t
    have h₂ := right t
    have h₃ := fits t
    have h₄ : 3 ≤ start t := Nat.le_add_right _ _
    omega
  let m := fun t => w (i t+1) (a t) (L (j t+1))
  let p := fun t => w (i t+2) (a t) (L (j t+1))
  have bm (t : Fin N) : 0 < m t ∧ m t ≤ n :=
    W₀.bounds _ _ _ (by have := row t; omega) (length_pos _) (by have := margin t; omega)
  have bp (t : Fin N) : 0 < p t ∧ p t ≤ n :=
    W₀.bounds _ _ _ (by have := row t; omega) (length_pos _) (by have := margin t; omega)
  let code : Fin N → Fin (2*d+4) × Fin (Nat.log 2 n+1) × Fin (Nat.log 2 n+1) :=
    fun t => (⟨i t, by have := row t; omega⟩,
      ⟨Nat.log 2 (m t), Nat.lt_succ_of_le (Nat.log_mono_right (bm t).2)⟩,
      ⟨Nat.log 2 (p t), Nat.lt_succ_of_le (Nat.log_mono_right (bp t).2)⟩)
  obtain ⟨⟨l,x,y⟩,e,same⟩ := ordered_fiber (m := 4*k) code (by
    simp only [Fintype.card_prod, Fintype.card_fin, N]
    exact le_of_eq (by ring))
  have eqRow (t) : i (e t) = l.val := congrArg (fun z => z.1.val) (same t)
  have eqM (t) : Nat.log 2 (m (e t)) = x.val := congrArg (fun z => z.2.1.val) (same t)
  have eqP (t) : Nat.log 2 (p (e t)) = y.val := congrArg (fun z => z.2.2.val) (same t)
  refine ⟨l.val, 2^x.val, 2^y.val, fun t => a (e t), fun t => j (e t), ?_,
    ⟨Nat.pow_pos (by decide), Nat.pow_pos (by decide)⟩,
    fun t => margin (e t), ?_, ?_, ?_, ?_⟩
  · let t : Fin (4*k) := ⟨0, by omega⟩
    rw [← eqRow t]
    exact lt_of_lt_of_le (row (e t)) rows
  · intro t u lt
    have h₁ := spaced (e.strictMono lt)
    have h₂ := right (e t)
    have h₃ := left (e u)
    omega
  · intro t
    rw [← eqRow t]
    exact test (e t)
  · intro t
    rw [← eqRow t]
    exact dyadic (bm (e t)).1 (eqM t)
  · intro t
    rw [← eqRow t]
    exact dyadic (bp (e t)).1 (eqP t)

/-- The parameters from `BDR.Bounds` suffice for the window selection. -/
theorem find_windows (W : Widths n h r w) (hn : 2 ≤ n) (rows : H n ≤ h)
    (enough : tracks n ≤ r) :
    ∃ i m p a j, Selected w (K n) h r i m p a j :=
  find_windows_of W (D n) (by have := K_ge_two n; omega) (pow_D_gt n hn) rows enough

/-! ## Converting widths to swaps

A row is coordinatized by natural numbers smaller than `n`. Each token
has an identity (a natural number on its row) as well as a position.
Arbitrarily many identities may occupy the same position. -/

/-- The interval occupied by track `a` on row `i` is
`[lo i a, hi i (a+1))`. -/
structure Grid (n h r : ℕ) where
  lo : ℕ → ℕ → ℕ
  hi : ℕ → ℕ → ℕ
  pos : ℕ → ℕ → ℕ
  up : ℕ → Finset ℕ
  down : ℕ → Finset ℕ
  track : ∀ i a, i < h → a < r → lo i a < hi i (a+1) ∧ hi i (a+1) ≤ n
  ordered : ∀ i a b, i < h → 0 < a → a ≤ b → b < r → hi i a ≤ lo i b

namespace Grid

variable (G : Grid n h r)

def span (i a s : ℕ) := G.hi i (a+s) - G.lo i a

def tokens (i a s : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.filter fun x => G.lo i a ≤ G.pos i x ∧ G.pos i x < G.hi i (a+s)

/-- Supply in a two-track extension of `[a,a+s)`, retaining a spare track
at each end. The target row is `i+1`. -/
def Supply : Prop :=
  ∀ i a s, i+2 < h → 3 ≤ a → 0 < s → a+s+3 ≤ r →
    G.span i a s ≤ (G.tokens (i+1) (a-2) (s+4) (G.up (i+1))).card ∧
    G.span (i+2) a s ≤ (G.tokens (i+1) (a-2) (s+4) (G.down (i+1))).card

private theorem left_mono {i a b : ℕ} (hi : i < h) (hab : a ≤ b) (hb : b < r) :
    G.lo i a ≤ G.lo i b := by
  rcases hab.eq_or_lt with e | lt
  · rw [e]
  exact le_trans (G.track i a hi (by omega)).1.le (G.ordered i (a+1) b hi (by omega) lt hb)

private theorem right_mono {i a b : ℕ} (hi : i < h) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ r) :
    G.hi i a ≤ G.hi i b := by
  rcases hab.eq_or_lt with e | lt
  · rw [e]
  have ht := G.track i (b-1) hi (by omega)
  rw [show b-1+1=b by omega] at ht
  exact le_trans (G.ordered i a (b-1) hi ha (by omega) (by omega)) ht.1.le

theorem widths : Widths n h r G.span := by
  constructor
  · intro i a s hi hs hr
    have ht := G.track i (a+s-1) hi (by omega)
    rw [show a+s-1+1=a+s by omega] at ht
    have := G.left_mono hi (show a ≤ a+s-1 by omega) (by omega)
    unfold span
    omega
  · intro i a s b t hi ht hab hbt hr
    have := G.left_mono hi hab (by omega)
    have := G.right_mono hi (by omega) hbt hr
    unfold span
    omega

private theorem tokens_mono {i a s b t : ℕ} {T : Finset ℕ}
    (hi : i < h) (ht : 0 < t) (hab : a ≤ b) (endle : b+t ≤ a+s) (hr : a+s ≤ r) :
    G.tokens i b t T ⊆ G.tokens i a s T := by
  intro x hx
  obtain ⟨hx, lo, up⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx, le_trans (G.left_mono hi hab (by omega)) lo,
    lt_of_lt_of_le up (G.right_mono hi (by omega) endle hr)⟩

private theorem earlier {i a s b t x y : ℕ} {T U : Finset ℕ}
    (hi : i < h) (hs : 0 < s) (ht : 0 < t) (gap : a+s ≤ b) (hr : b+t ≤ r)
    (hx : x ∈ G.tokens i a s T) (hy : y ∈ G.tokens i b t U) :
    G.pos i x < G.pos i y := by
  exact lt_of_lt_of_le (Finset.mem_filter.mp hx).2.2 <|
    le_trans (G.ordered i (a+s) b hi (by omega) gap (by omega)) (Finset.mem_filter.mp hy).2.1

/-- A list of forward swaps with gains bounded by `M`. The strict separation
of all chosen up and down tokens will also be recorded in the conclusion. -/
structure Swaps (i a s count M : ℕ) (X Y : Fin count → ℕ) : Prop where
  up_inj : Function.Injective X
  down_inj : Function.Injective Y
  disjoint : ∀ t u, X t ≠ Y u
  up_mem : ∀ t, X t ∈ G.tokens i a s (G.up i)
  down_mem : ∀ t, Y t ∈ G.tokens i a s (G.down i)
  gain : ∀ t, G.pos i (X t) < G.pos i (Y t) ∧ G.pos i (Y t) - G.pos i (X t) ≤ M

private theorem pick {S : Finset ℕ} {c : ℕ} (size : c ≤ S.card) :
    ∃ f : Fin c → ℕ, Function.Injective f ∧ ∀ t, f t ∈ S :=
  ⟨fun t => S.orderEmbOfFin rfl (Fin.castLE size t),
    (S.orderEmbOfFin rfl).injective.comp (Fin.castLEOrderEmb size).injective,
    fun t => S.orderEmbOfFin_mem rfl (Fin.castLE size t)⟩

private def quota (k p : ℕ) := (p-1) / k + 1

private theorem quota_le {p t : ℕ} (hk : 0 < k) (hp : 0 < p) (ht : p ≤ k*t) :
    quota k p ≤ t := by
  rw [Nat.mul_comm] at ht
  exact (Nat.div_lt_iff_lt_mul hk).2 (by omega)

private theorem quota_many (hk : 0 < k) (p : ℕ) : 2*p ≤ 2*k*quota k p := by
  have h₁ := (Nat.div_lt_iff_lt_mul hk).1 (Nat.lt_succ_self ((p-1)/k))
  change p-1 < quota k p*k at h₁
  have h₂ : p ≤ quota k p * k := by omega
  calc
    _ ≤ 2 * (quota k p * k) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

/-- The enlarged children partition the parent. Pair tokens from the
two children, retaining at least the ceiling of `p/k` distinct pairs. -/
private theorem local_swaps (supply : G.Supply) {i a j p M : ℕ} (hk : 0 < k) (hp : 0 < p)
    (hi : i+2 < h) (ha : 3 ≤ a) (hr : a+L (j+1)+3 ≤ r)
    (up : p ≤ k*G.span i (a+2) (L j))
    (down : p ≤ k*G.span (i+2) (a+L j+6) (L j))
    (bound : G.span (i+1) a (L (j+1)) ≤ M) :
    ∃ X Y, G.Swaps (i+1) a (L (j+1)) (quota k p) M X Y := by
  have len := L_succ j
  have hu := (supply i (a+2) _ hi (by omega) (length_pos j) (by omega)).1
  have hd := (supply i (a+L j+6) _ hi (by omega) (length_pos j) (by omega)).2
  obtain ⟨X, injX, memX⟩ := pick ((quota_le hk hp up).trans hu)
  obtain ⟨Y, injY, memY⟩ := pick ((quota_le hk hp down).trans hd)
  have before (t u) : G.pos (i+1) (X t) < G.pos (i+1) (Y u) :=
    G.earlier (by omega) (by omega) (by omega) (by omega) (by omega) (memX t) (memY u)
  have mx (t) : X t ∈ G.tokens (i+1) a (L (j+1)) (G.up (i+1)) :=
    G.tokens_mono (by omega) (by omega) (by omega) (by omega) (by omega) (memX t)
  have my (t) : Y t ∈ G.tokens (i+1) a (L (j+1)) (G.down (i+1)) :=
    G.tokens_mono (by omega) (by omega) (by omega) (by omega) (by omega) (memY t)
  refine ⟨X,Y,injX,injY,?_,mx,my,?_⟩
  · intro t u eq
    exact (before t u).ne (congrArg (G.pos (i+1)) eq)
  · intro t
    have lo := (Finset.mem_filter.mp (mx t)).2.1
    have top := (Finset.mem_filter.mp (my t)).2.2
    unfold span at bound
    exact ⟨before t t, by omega⟩

/-- Concatenating lists from separated windows preserves distinctness of
all tokens. The bounding window may include intervening unused tracks. -/
private theorem combine {i b s m c M : ℕ} (a t : Fin m → ℕ)
    (hi : i < h) (hr : b+s ≤ r)
    (inside : ∀ u, 0 < t u ∧ b ≤ a u ∧ a u + t u ≤ b+s)
    (sep : ∀ u v, u < v → a u + t u ≤ a v)
    (lists : ∀ u, ∃ X Y, G.Swaps i (a u) (t u) c M X Y) :
    ∃ X Y, G.Swaps i b s (m*c) M X Y := by
  choose X Y ok using lists
  let e : Fin (m*c) ≃ Fin m × Fin c := finProdFinEquiv.symm
  have same {u v : Fin m} {T U : Finset ℕ} {z}
      (hu : z ∈ G.tokens i (a u) (t u) T) (hv : z ∈ G.tokens i (a v) (t v) U) :
      u = v := by
    rcases lt_trichotomy u v with lt | eq | gt
    · exact False.elim <| (lt_irrefl _) <| G.earlier hi (inside u).1 (inside v).1
        (sep u v lt) ((inside v).2.2.trans hr) hu hv
    · exact eq
    · exact False.elim <| (lt_irrefl _) <| G.earlier hi (inside v).1 (inside u).1
        (sep v u gt) ((inside u).2.2.trans hr) hv hu
  have inj {T : Finset ℕ} {f : Fin m → Fin c → ℕ}
      (hin : ∀ u, Function.Injective (f u))
      (mem : ∀ u v, f u v ∈ G.tokens i (a u) (t u) T) :
      Function.Injective (fun x => f (e x).1 (e x).2) := by
    suffices hg : Function.Injective (fun z : Fin m × Fin c => f z.1 z.2) from
      hg.comp e.injective
    rintro ⟨u,z⟩ ⟨v,y⟩ (eq : f u z = f v y)
    have hmem := mem u z
    rw [eq] at hmem
    have := same hmem (mem v y)
    subst v
    rw [hin u eq]
  refine ⟨fun x => X (e x).1 (e x).2, fun x => Y (e x).1 (e x).2,
    inj (fun u => (ok u).up_inj) (fun u => (ok u).up_mem),
    inj (fun u => (ok u).down_inj) (fun u => (ok u).down_mem),
    ?_, ?_, ?_, fun x => (ok (e x).1).gain (e x).2⟩
  · intro x y eq
    have hmem := (ok (e x).1).up_mem (e x).2
    rw [eq] at hmem
    have us := same hmem ((ok (e y).1).down_mem (e y).2)
    rw [us] at eq
    exact (ok (e y).1).disjoint _ _ eq
  · intro x
    have hh := inside (e x).1
    exact G.tokens_mono hi hh.1 hh.2.1 hh.2.2 hr ((ok (e x).1).up_mem (e x).2)
  · intro x
    have hh := inside (e x).1
    exact G.tokens_mono hi hh.1 hh.2.1 hh.2.2 hr ((ok (e x).1).down_mem (e x).2)

/-- The first half of the selected intervals supplies the lower row.
Starting at the first track of the second half, use the upper row. -/
private theorem split_lists (supply : G.Supply) {i m p : ℕ} {a j : Fin (4*k) → ℕ}
    (hk : 0 < k) (S : Selected G.span k h r i m p a j) :
    ∃ b, 5 ≤ b ∧ b+4 ≤ r ∧
      (∃ X Y, G.Swaps (i+1) b (r-3-b) (2*k*quota k p) (2*m) X Y) ∧
      (∃ X Y, G.Swaps (i+2) 3 (b-4) (2*k*quota k m) (2*p) X Y) := by
  let early : Fin (2*k) → Fin (4*k) := fun t => ⟨t.val, by omega⟩
  let late : Fin (2*k) → Fin (4*k) := fun t => ⟨2*k+t.val, by omega⟩
  let u : Fin (4*k) := ⟨2*k, by omega⟩
  let v : Fin (4*k) := ⟨0, by omega⟩
  have row := S.interior
  have cut : 5 ≤ a u ∧ a u + 4 ≤ r := by
    have h₁ := S.margin v
    have h₂ := S.margin u
    have h₃ := S.separated v u (show (0:ℕ) < 2*k by omega)
    have h₄ := length_pos (j v+1)
    have h₅ := length_pos (j u+1)
    omega
  refine ⟨a u,cut.1,cut.2,?_,?_⟩
  · apply G.combine (fun t => a (late t)) (fun t => L (j (late t)+1)) (by omega) (by omega)
    · intro t
      have h₁ : a u ≤ a (late t) := by
        have le : u ≤ late t := show 2*k ≤ 2*k+t.val from Nat.le_add_right _ _
        rcases le.eq_or_lt with e | lt
        · rw [e]
        have := S.separated _ _ lt
        omega
      have h₂ := S.margin (late t)
      exact ⟨length_pos _, h₁, by omega⟩
    · intro x y lt
      have hh : late x < late y := Nat.add_lt_add_left lt _
      exact le_trans (Nat.le_succ _) (S.separated _ _ hh)
    · intro t
      obtain ⟨up,down,_⟩ := S.tests (late t)
      exact G.local_swaps supply hk S.positive.2 (by omega) (S.margin _).1
        (S.margin _).2 ((S.lower _).1.trans up) ((S.lower _).1.trans down)
        (S.upper _).2.le
  · apply G.combine (fun t => a (early t)) (fun t => L (j (early t)+1)) (by omega) (by omega)
    · intro t
      have h₁ := S.separated (early t) u t.isLt
      exact ⟨length_pos _, (S.margin (early t)).1, by omega⟩
    · intro x y lt
      have hh : early x < early y := lt
      exact le_trans (Nat.le_succ _) (S.separated _ _ hh)
    · intro t
      obtain ⟨_,_,up,down⟩ := S.tests (early t)
      exact G.local_swaps (i := i+1) supply hk S.positive.1 (by omega) (S.margin _).1
        (S.margin _).2 ((S.upper _).1.trans up) ((S.upper _).1.trans down)
        (S.lower _).2.le

/-- A nonempty subcollection of distinct forward swaps on the row
earns the specified total in the indicated window. -/
def Earns (i a s gain : ℕ) : Prop :=
  ∃ c M X Y, G.Swaps i a s c M X Y ∧
    ∃ A : Finset (Fin c), A.Nonempty ∧
      (∑ t ∈ A, (G.pos i (Y t) - G.pos i (X t))) = gain

/-- Both interior rows earn the same positive total. Each window has
three spare tracks at both ends, with one additional track separating
the lower window (earlier) from the upper window (later). -/
def EqualGains : Prop :=
  ∃ i a s b t gain, i+3 < h ∧ 0 < s ∧ 0 < t ∧ 3 ≤ b ∧
    b+t+1 ≤ a ∧ a+s+3 ≤ r ∧ 0 < gain ∧
    G.Earns (i+1) a s gain ∧ G.Earns (i+2) b t gain

/-- Ordered-grid equal gains at arbitrary base and depth. -/
theorem equal_gains_of (supply : G.Supply) (d : ℕ) (hk : 0 < k) (size : n^2 < k^d)
    (rows : 2*d+4 ≤ h)
    (enough : 6 + (4*k*(2*d+4)*(Nat.log 2 n + 1)^2)*(L d+1) ≤ r) : G.EqualGains := by
  obtain ⟨i,m,p,a,j,S⟩ := find_windows_of G.widths d hk size rows enough
  obtain ⟨b,lo,hi,⟨X,Y,U⟩,⟨X',Y',V⟩⟩ := G.split_lists supply hk S
  let f := fun t => G.pos (i+1) (Y t) - G.pos (i+1) (X t)
  let g := fun t => G.pos (i+2) (Y' t) - G.pos (i+2) (X' t)
  have hf (t) : 0 < f t ∧ f t ≤ 2*m := ⟨Nat.sub_pos_of_lt (U.gain t).1, (U.gain t).2⟩
  have hg (t) : 0 < g t ∧ g t ≤ 2*p := ⟨Nat.sub_pos_of_lt (V.gain t).1, (V.gain t).2⟩
  have pos := S.positive
  obtain ⟨A,B,ha,hb,heq⟩ := BDR.two_lists_equal_sum (a := 2*m) (b := 2*p) f g
    (by omega) (by omega) (quota_many hk p) (quota_many hk m) hf hg
  refine ⟨i,b,r-3-b,3,b-4,∑ t ∈ A, f t, S.interior,by omega,by omega,le_rfl,
    by omega,by omega, Finset.sum_pos (fun t _ => (hf t).1) ha, ?_, ?_⟩
  · exact ⟨_,_,X,Y,U,A,ha,rfl⟩
  · exact ⟨_,_,X',Y',V,B,hb,heq.symm⟩

/-- Section 2.5 with the chosen parameters. This implication begins
with just the ordered tracks and the two supply inequalities. -/
theorem equal_gains (supply : G.Supply) (hn : 2 ≤ n) (rows : H n ≤ h)
    (enough : tracks n ≤ r) : G.EqualGains :=
  G.equal_gains_of supply (D n) (by have := K_ge_two n; omega) (pow_D_gt n hn) rows enough

end Grid
end BDR.OrderedGrid
