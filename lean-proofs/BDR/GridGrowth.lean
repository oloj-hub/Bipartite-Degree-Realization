import BDR.MarkedGrid

/-!
# Growth on a fixed row

Write all dyadic parameters as their binary exponents. Thus one unit of
height is `T`, and the raw count threshold `X / B²` is the inequality
`X ≤ count + 2*T` between exponents. This keeps strict comparisons exact.

The input is the interval of common rows, the actual sign sequences,
old groups and enclosing swaps, and the three exclusions in the chosen
representative. Only the first two exclusions are used for growth.
The third is applied to distinct scales extracted on that same row.
-/

namespace BDR.Sharp.GridGrowth

open Function

/-- A row of the representative. The value true denotes up tokens. -/
structure Stock where
  tokens : Bool → Finset ℕ
  pos : ℕ → ℕ
  disjoint : Disjoint (tokens true) (tokens false)

namespace Stock

variable (s : Stock)

/-- In a positive swap the left token is an up token. Injectivity
within each sequence guarantees disjoint swaps of the indicated sign. -/
def Signs (count Y : ℕ) : Prop :=
  ∀ side : Bool, ∃ x y : Fin (2^count) → ℕ, Injective x ∧ Injective y ∧
    ∀ k, x k ∈ s.tokens side ∧ y k ∈ s.tokens (!side) ∧
      s.pos (x k) < s.pos (y k) ∧ s.pos (y k) ≤ s.pos (x k) + 2^Y

/-- The two old groups have the same type. Their joint span is at
most `2^X` and all their positions lie in the old region [lo,hi]. -/
def Groups (side : Bool) (count X lo hi : ℕ) : Prop :=
  ∃ x y : Fin (2^count) → ℕ, Injective x ∧ Injective y ∧
    ∀ k l, x k ∈ s.tokens side ∧ y l ∈ s.tokens side ∧
      lo ≤ s.pos (x k) ∧ s.pos (x k) < s.pos (y l) ∧ s.pos (y l) ≤ hi ∧
      s.pos (y l) ≤ s.pos (x k) + 2^X

/-- The positive primary swaps of (31) enclose the old groups. -/
def Encloses (count U lo hi : ℕ) : Prop :=
  ∃ x y : Fin (2^count) → ℕ, Injective x ∧ Injective y ∧
    ∀ k, x k ∈ s.tokens true ∧ y k ∈ s.tokens false ∧
      s.pos (x k) < lo ∧ hi < s.pos (y k) ∧ s.pos (y k) ≤ s.pos (x k) + 2^U

/-- Both swaps in each triple use its third token. Their gains differ
by the positive distance between its first two tokens. The interval
containing all three positions bounds the two individual magnitudes. -/
def Triples (count X U : ℕ) : Prop :=
  ∃ (side : Bool) (x y z : Fin (2^count) → ℕ),
    Injective x ∧ Injective y ∧ Injective z ∧
    (∀ k l, s.pos (x k) < s.pos (y l)) ∧
    ∀ k, x k ∈ s.tokens side ∧ y k ∈ s.tokens side ∧ z k ∈ s.tokens (!side) ∧
      s.pos (y k) ≤ s.pos (x k) + 2^X ∧
      (if side then s.pos (y k) < s.pos (z k) ∧ s.pos (z k) ≤ s.pos (x k) + 2^U
       else s.pos (z k) < s.pos (x k) ∧ s.pos (y k) ≤ s.pos (z k) + 2^U)

/-- Pair one token from each old group with the opposite endpoint of
an enclosing swap. Only the smaller of the two supplies is needed. -/
theorem triples_of_groups {side : Bool} {a b c X U lo hi : ℕ}
    (old : s.Groups side a X lo hi) (primary : s.Encloses b U lo hi)
    (ha : c ≤ a) (hb : c ≤ b) : s.Triples c X U := by
  obtain ⟨x,y,hx,hy,h⟩ := old
  obtain ⟨v,w,hv,hw,g⟩ := primary
  let i := Fin.castLEEmb (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  let j := Fin.castLEEmb (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  have sep (k l : Fin (2^c)) : s.pos (x (i k)) < s.pos (y (i l)) := (h (i k) (i l)).2.2.2.1
  cases side with
  | true =>
    refine ⟨true, x ∘ i, y ∘ i, w ∘ j, hx.comp i.injective, hy.comp i.injective,
      hw.comp j.injective, sep, ?_⟩
    intro k
    obtain ⟨mx,my,low,_,high,diff⟩ := h (i k) (i k)
    obtain ⟨_,mw,left,right,span⟩ := g (j k)
    exact ⟨mx,my,mw,diff,high.trans_lt right,
      span.trans (Nat.add_le_add_right (left.le.trans low) _)⟩
  | false =>
    refine ⟨false, x ∘ i, y ∘ i, v ∘ j, hx.comp i.injective, hy.comp i.injective,
      hv.comp j.injective, sep, ?_⟩
    intro k
    obtain ⟨mx,my,low,_,high,diff⟩ := h (i k) (i k)
    obtain ⟨mv,_,left,right,span⟩ := g (j k)
    exact ⟨mx,my,mv,diff,left.trans_le low, (high.trans right.le).trans span⟩

end Stock

def Neighbors (x y : ℕ) : Prop := x+1 = y ∨ y+1 = x

/-- Minimum dyadic exponent on a neighboring row one time earlier. -/
def mu (u : ℕ → ℕ → ℕ) (x t : ℕ) := min (u (x-1) (t-1)) (u (x+1) (t-1))

/-- Common rows K = [L,R], their early heights, and the supplies
from (18), (29)–(31). The exponent P is log₂ P₀ and ρ is measured in
base B. The numerical margins are eventual along the assumed sequence. -/
structure Data (T : ℕ) where
  L : ℕ
  R : ℕ
  center : ℕ
  M : ℕ
  P : ℕ
  ρ : ℕ
  u : ℕ → ℕ → ℕ
  stock : ℕ → Stock
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  U : ℕ → ℕ
  N : ℕ → ℕ
  large : 30 ≤ T
  margin : 820 * ρ ≤ T
  separation : 2*M + T*T ≤ 2*P
  length : L+19 ≤ R
  mono : ∀ x t t', L ≤ x → x ≤ R → t ≤ t' → t' ≤ T+1 → u x t ≤ u x t'
  lower : ∀ x t, L ≤ x → x ≤ R → t ≤ T+1 → t / 2 * T ≤ u x t
  upper : ∀ x, L ≤ x → x ≤ R → x % 2 = center % 2 → u x (T+1) ≤ M
  signs : ∀ x t, L < x → x < R → 0 < t → t ≤ T+1 →
    (stock x).Signs (mu u x t - 1) (u x t)
  groups : ∀ x y t, L ≤ x → x ≤ R → Neighbors x y → 0 < t → t ≤ T+1 →
    (stock x).Groups (decide (y < x)) (u y (t-1) - 1) (u x t) (lo x) (hi x)
  enclosing : ∀ x, L ≤ x → x ≤ R → (stock x).Encloses (N x) (U x) (lo x) (hi x)
  count : ∀ x, L ≤ x → x ≤ R → T + P ≤ N x

variable {T : ℕ}

/-- The allowed dyadic interval (32). -/
def Data.Allowed (d : Data T) (X : ℕ) : Prop :=
  T*T ≤ 10*X ∧ X + 410*d.ρ*T ≤ d.P

/-- A list of distinct packet heights at one vertex in the representative. -/
def Data.Scales (d : Data T) (x Z : ℕ) : Prop :=
  ∃ τ : Fin (T / 30) → ℕ, (∀ k, τ k ≤ 10*T ∧ d.u x (τ k) ≤ Z) ∧
    ∀ k l, k < l → d.u x (τ k) + T ≤ d.u x (τ l)

/-- The first two exclusions under the common tree conditions. The raw
counts may be rounded down to powers of two. Each count comparison
below is the cross-multiplied comparison in binary exponents. -/
structure FirstTwo (d : Data T) : Prop where
  one : ∀ x Y a, d.L ≤ x → x ≤ d.R → d.Allowed Y →
    (d.stock x).Signs a Y → Y ≤ a + 2*T → False
  two : ∀ x y X Y a b, d.L ≤ x → x ≤ d.R → d.L ≤ y → y ≤ d.R →
    d.Allowed X → d.Allowed Y → (d.stock x).Signs a Y → X ≤ a + 2*T →
    (d.stock y).Triples b X (d.U y) → Y ≤ b + 2*T → False

/-- The third test uses the heights at one vertex. -/
structure Excluded (d : Data T) : Prop extends FirstTwo d where
  packets : ∀ x y Y Z a, d.L ≤ x → x ≤ d.R → d.L ≤ y → y ≤ d.R →
    d.Allowed Y → d.Allowed Z → (d.stock x).Signs a Y → Z ≤ a + 2*T →
    d.Scales y Z → False

variable (d : Data T)

/-- Include the time just before the middle of the interval, since
that time is used for the groups on the neighboring row. -/
theorem allowed {x t : ℕ} (hl : d.L ≤ x) (hr : x ≤ d.R)
    (ht : T ≤ 2*(t+1)) (ht' : t ≤ T+1) (hm : d.u x t ≤ d.M) :
    d.Allowed (d.u x t) := by
  have large := d.large
  constructor
  · calc
      T*T ≤ (10*(t/2))*T := Nat.mul_le_mul_right T (by omega)
      _ ≤ 10*d.u x t := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (d.lower x t hl hr ht')
  · have h := Nat.mul_le_mul_right T d.margin
    have he : 820 * d.ρ * T = 2 * (410 * d.ρ * T) := by ring
    have := d.separation
    omega

private theorem minimizing_neighbor (x t : ℕ) (hx : 0 < x) :
    ∃ i, Neighbors x i ∧ d.u i (t-1) = mu d.u x t := by
  unfold mu
  rcases min_choice (d.u (x-1) (t-1)) (d.u (x+1) (t-1)) with h | h
  · exact ⟨x-1, Or.inr (by omega), h.symm⟩
  · exact ⟨x+1, Or.inl rfl, h.symm⟩

/-- A neighboring height must drop. Otherwise the raw sequences on x
already meet the threshold for the one-vertex test. -/
theorem neighbor_drop (ex : FirstTwo d) {x t : ℕ} (hl : d.L < x) (hr : x < d.R)
    (ht : T ≤ 2*t) (ht' : t ≤ T+1) (hm : d.u x t ≤ d.M) :
    mu d.u x t < d.u x t := by
  by_contra! h
  have := d.large
  have hY := allowed d hl.le hr.le (by omega) ht' hm
  exact ex.one x _ _ hl.le hr.le hY (d.signs x t hl hr (by omega) ht') (by omega)

/-- If the two-step increase were at most one, the old groups on
the minimizing neighbor would form enough triples for the second test. -/
theorem two_step (ex : FirstTwo d) {j t : ℕ} (hl : d.L < j) (hr : j < d.R)
    (ht : T ≤ 2*t) (ht' : t ≤ T) (hm : d.u j t ≤ d.M) :
    d.u j (t-2) + T < d.u j t := by
  by_contra! small
  have large := d.large
  have drop := neighbor_drop d ex hl hr ht (by omega) hm
  obtain ⟨i,near,he⟩ := minimizing_neighbor d j t (by omega)
  have hi : d.L ≤ i ∧ i ≤ d.R := by unfold Neighbors at near; omega
  have rev : Neighbors i j := near.symm
  have hX := allowed d hi.1 hi.2 (t := t-1) (by omega) (by omega)
    (he.le.trans (drop.le.trans hm))
  have hY := allowed d hl.le hr.le (t := t) (by omega) (by omega) hm
  have groups := d.groups i j (t-1) hi.1 hi.2 rev (by omega) (by omega)
  rw [show t-1-1 = t-2 by omega] at groups
  have count := d.count i hi.1 hi.2
  have low := hY.2
  let c := d.u j t - T - 1
  have triples := (d.stock i).triples_of_groups (c := c) groups
    (d.enclosing i hi.1 hi.2) (by unfold c; omega) (by unfold c; omega)
  exact ex.two j i _ _ _ _ hl.le hr.le hi.1 hi.2 hX hY
    (d.signs j t hl hr (by omega) (by omega)) (by omega) triples (by unfold c; omega)

/-- Pick the low row of the prescribed parity first,
then fix one of its minimizing neighbors for all remaining times. -/
theorem fixed_growth (ex : FirstTwo d) :
    ∃ j l, d.L < j ∧ j < d.R ∧ d.L < l ∧ l < d.R ∧ Neighbors l j ∧
      d.u j T = mu d.u l (T+1) ∧ d.u j T < d.u l (T+1) ∧ d.u l (T+1) ≤ d.M ∧
      ∀ t, T ≤ 2*t → t ≤ T → d.u j (t-2) + T < d.u j t := by
  have len := d.length
  obtain ⟨l, hl, hr, parity⟩ :
      ∃ l, d.L+4 ≤ l ∧ l+4 ≤ d.R ∧ l % 2 = d.center % 2 := by
    by_cases h : (d.L+4) % 2 = d.center % 2
    · exact ⟨d.L+4, le_rfl, by omega, h⟩
    · exact ⟨d.L+5, by omega, by omega, by omega⟩
  have low := d.upper l (by omega) (by omega) parity
  have drop := neighbor_drop d ex (by omega) (by omega) (by omega) le_rfl low
  obtain ⟨j, near, he⟩ := minimizing_neighbor d l (T+1) (by omega)
  change d.u j T = mu d.u l (T+1) at he
  have hj : d.L < j ∧ j < d.R := by unfold Neighbors at near; omega
  have lt := he.trans_lt drop
  refine ⟨j, l, hj.1, hj.2, by omega, by omega, near, he, lt, low, ?_⟩
  intro t ht ht'
  have h := d.mono j t T hj.1.le hj.2.le ht' (by omega)
  exact two_step d ex hj.1 hj.2 ht ht' (h.trans (lt.le.trans low))

/-- Every other time suffices. Use exactly ⌊T/30⌋ times starting
strictly after ⌊T/2⌋, so the rounding convention does not matter. -/
theorem separated_scales {j : ℕ} (hl : d.L ≤ j) (hr : j ≤ d.R)
    (growth : ∀ t, T ≤ 2*t → t ≤ T → d.u j (t-2) + T < d.u j t) :
    d.Scales j (d.u j T) := by
  let τ (k : Fin (T/30)) := T/2 + 1 + 2*k.val
  have times (k : Fin (T/30)) : T ≤ 2*τ k ∧ τ k ≤ T := by
    unfold τ
    have := k.isLt
    omega
  refine ⟨τ, ?_, ?_⟩
  · intro k
    have le := (times k).2
    exact ⟨by omega, d.mono j _ _ hl hr le (by omega)⟩
  · intro k l h
    have ht := times l
    have le : τ k ≤ τ l - 2 := by
      unfold τ
      have := Fin.lt_def.mp h
      omega
    exact (Nat.add_le_add_right (d.mono j _ _ hl hr le (by omega)) T).trans
      (growth _ ht.1 ht.2).le

/-- The neighboring row supplies both signs and the fixed row
supplies the separated scales, contradicting the last exclusion. -/
theorem contradiction (ex : Excluded d) : False := by
  obtain ⟨j,l,hj,hj',hl,hl',_,he,lt,low,growth⟩ := fixed_growth d ex.toFirstTwo
  have hY := allowed d hl.le hl'.le (by omega) le_rfl low
  have hZ := allowed d hj.le hj'.le (by omega) (by omega) (lt.le.trans low)
  have := d.large
  exact ex.packets l j _ _ _ hl.le hl'.le hj.le hj'.le hY hZ
    (d.signs l (T+1) hl hl' (by omega) le_rfl) (by omega)
    (separated_scales d hj.le hj'.le growth)

end BDR.Sharp.GridGrowth
