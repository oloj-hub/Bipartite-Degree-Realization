import BDR.ContactData

/-! The two claims about interior windows in Section 2.4. We use the
contacts two tracks beyond either end of a window. The corresponding
count witnesses lie on opposite sides of the entire neighboring window. -/

namespace BDR.OrderedGrid.Grid
open BDR.Exchange

variable {N n h r : ℕ} {G : Grid N h r} {d : ℕ → ℕ} {R S : Finset ℕ}
    {isX : ℕ → Bool} {x y : ℕ → ℕ → ℕ}

private theorem counts_decrease (D : Multiset ℕ) : Antitone (countGE D) := by
  intro a b hab
  induction D using Multiset.induction_on with
  | empty => simp [countGE]
  | cons x D ih =>
    simp only [countGE, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    split <;> split <;> omega

private theorem count_interval (D : Finset ℕ) (d : ℕ → ℕ) (a b : ℕ) (hab : a ≤ b) :
    countGE (D.val.map d) a - countGE (D.val.map d) (b+1) =
    ((D.filter (fun v => a ≤ d v ∧ d v ≤ b)).card : ℤ) := by
  induction D using Finset.induction_on with
  | empty => simp [countGE]
  | @insert v D hv ih =>
    rw [Finset.filter_insert, Finset.insert_val_of_notMem hv, Multiset.map_cons]
    have ho : v ∉ D.filter (fun u => a ≤ d u ∧ d u ≤ b) := fun h' =>
      hv (Finset.mem_filter.mp h').1
    simp only [countGE, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    split <;> split <;> split <;> (try simp only [Finset.card_insert_of_notMem ho]) <;> omega

private theorem TokenData.width_grade (T : G.TokenData n d R S isX)
    {i a s : ℕ} (hi : i < h) (hs : 0 < s) (hr : a+s ≤ r) :
    G.low n isX i a s + G.span i a s = G.high n isX i a s + 1 := by
  have hb := T.bounds i a s hi hs hr
  cases hx : isX i <;> simp [low, high, span, hx] <;> omega

private theorem TokenData.count_tokens (T : G.TokenData n d R S isX)
    {i a s : ℕ} (hi : i < h) (hs : 0 < s) (hr : a+s ≤ r)
    {D : Finset ℕ} (hd : D ⊆ G.up i ∪ G.down i) :
    countGE (D.val.map d) (G.low n isX i a s) -
      countGE (D.val.map d) (G.high n isX i a s + 1) = ((G.tokens i a s D).card : ℤ) := by
  have hb := T.bounds i a s hi hs hr
  have ha : G.low n isX i a s ≤ G.high n isX i a s := by
    cases hx : isX i <;> simp [low, high, hx] <;> omega
  rw [count_interval D d _ _ ha]
  have he : D.filter (fun v => G.low n isX i a s ≤ d v ∧ d v ≤ G.high n isX i a s) =
      G.tokens i a s D := by
    ext v
    by_cases hv : v ∈ D
    · cases hx : isX i
      · have := T.inc i v hi hx (hd hv)
        simp [tokens, low, high, hx, hv]
        omega
      · have := T.dec i v hi hx (hd hv)
        simp [tokens, low, high, hx, hv]
        omega
    · simp [tokens, hv]
  rw [he]

/-- An individual contact in the track interval is in its full window. -/
private theorem TokenData.inside (T : G.TokenData n d R S isX)
    {i a s j z : ℕ} (hi : i < h) (ha : a ≤ j) (hj : j < a+s) (hr : a+s ≤ r)
    (hz : G.low n isX i j 1 ≤ z ∧ z ≤ G.high n isX i j 1) :
    G.low n isX i a s ≤ z ∧ z ≤ G.high n isX i a s := by
  have hl : G.lo i a ≤ G.lo i j := by
    rcases ha.eq_or_lt with e | e
    · rw [e]
    exact le_trans (G.track i a hi (by omega)).1.le
      (G.ordered i (a+1) j hi (by omega) e (by omega))
  have hu : G.hi i (j+1) ≤ G.hi i (a+s) := by
    by_cases e : j+1 = a+s
    · rw [e]
    have ht := T.bounds i (a+s-1) 1 hi (by omega) (by omega)
    rw [show a+s-1+1 = a+s by omega] at ht
    exact le_trans (G.ordered i (j+1) (a+s-1) hi (by omega) (by omega) (by omega)) ht.1.le
  cases hx : isX i <;> simp [low, high, hx] at hz ⊢ <;> omega

private theorem TokenData.count_sides (T : G.TokenData n d R S isX)
    {i a s L U : ℕ} {v : ℕ → ℕ} (hi : i < h)
    (ha : 3 ≤ a) (hs : 0 < s) (hr : a+s+3 ≤ r)
    (hv : ∀ j, j < r → G.low n isX i j 1 ≤ v j ∧ v j ≤ G.high n isX i j 1)
    (hl : min (v (a-2-1)) (v (a-2+1)) ≤ L ∧ L ≤ max (v (a-2-1)) (v (a-2+1)))
    (hu : min (v (a+s+1-1)) (v (a+s+1+1)) ≤ U ∧ U ≤ max (v (a+s+1-1)) (v (a+s+1+1))) :
    (L < G.low n isX i a s ∧ G.high n isX i a s < U) ∨
    (U < G.low n isX i a s ∧ G.high n isX i a s < L) := by
  have left (j : ℕ) (hj : j < a) :
      (isX i = true → G.high n isX i a s < v j) ∧
      (isX i = false → v j < G.low n isX i a s) := by
    have sep := T.separated i j 1 a s hi (by omega) hs hj (by omega)
    have hy := hv j (by omega)
    exact ⟨fun hx => lt_of_lt_of_le (sep.1 hx) hy.1, fun hx => lt_of_le_of_lt hy.2 (sep.2 hx)⟩
  have right (j : ℕ) (hj : a+s ≤ j) (hj' : j < r) :
      (isX i = true → v j < G.low n isX i a s) ∧
      (isX i = false → G.high n isX i a s < v j) := by
    have sep := T.separated i a s j 1 hi hs (by omega) hj hj'
    have hy := hv j hj'
    exact ⟨fun hx => lt_of_le_of_lt hy.2 (sep.1 hx), fun hx => lt_of_lt_of_le (sep.2 hx) hy.1⟩
  have l₁ := left (a-2-1) (by omega)
  have l₂ := left (a-2+1) (by omega)
  have r₁ := right (a+s+1-1) (by omega) (by omega)
  have r₂ := right (a+s+1+1) (by omega) (by omega)
  cases hx : isX i <;> simp only [hx, Bool.false_eq_true, Bool.true_eq_false,
    true_implies, false_implies, true_and, and_true] at l₁ l₂ r₁ r₂ <;> omega

private theorem TokenData.in_row (T : G.TokenData n d R S isX)
    {i j C : ℕ} {v : ℕ → ℕ} (hi : i < h) (hj : 0 < j) (hr : j+1 < r)
    (hv : ∀ t, t < r → G.low n isX i t 1 ≤ v t ∧ v t ≤ G.high n isX i t 1)
    (hC : min (v (j-1)) (v (j+1)) ≤ C ∧ C ≤ max (v (j-1)) (v (j+1))) :
    G.low n isX i 0 r ≤ C ∧ C ≤ G.high n isX i 0 r := by
  have h₁ := T.inside (a := 0) (s := r) hi (by omega) (by omega) (by omega) (hv (j-1) (by omega))
  have h₂ := T.inside (a := 0) (s := r) hi (by omega) (by omega) (by omega) (hv (j+1) hr)
  omega

/-- A count witness lies between the two counts at the endpoints of
the enlarged window. -/
private theorem TokenData.count_in_window (T : G.TokenData n d R S isX)
    {i a s j z C : ℕ} {D : Multiset ℕ} (hi : i < h)
    (ha : a ≤ j) (hj : j < a+s) (hr : a+s ≤ r)
    (hz : G.low n isX i j 1 ≤ z ∧ z ≤ G.high n isX i j 1)
    (hl : countGE D (z+1) ≤ (C : ℤ)) (hu : (C : ℤ) ≤ countGE D z) :
    countGE D (G.high n isX i a s + 1) ≤ (C : ℤ) ∧ (C : ℤ) ≤ countGE D (G.low n isX i a s) := by
  have hin := T.inside hi ha hj hr hz
  exact ⟨le_trans (counts_decrease D (Nat.succ_le_succ hin.2)) hl,
    le_trans hu (counts_decrease D hin.1)⟩

/-- Both count and supply estimates for a single interface. -/
private theorem TokenData.interface (T : G.TokenData n d R S isX)
    {i l a s : ℕ} {u v : ℕ → ℕ} {D : Finset ℕ}
    (hi : i < h) (hl : l < h) (ha : 3 ≤ a) (hs : 0 < s) (hr : a+s+3 ≤ r)
    (hd : D ⊆ G.up i ∪ G.down i)
    (hu : ∀ j, j < r → G.low n isX i j 1 ≤ u j ∧ u j ≤ G.high n isX i j 1)
    (hv : ∀ j, j < r → G.low n isX l j 1 ≤ v j ∧ v j ≤ G.high n isX l j 1)
    (hc : ∀ j, 0 < j → j+1 < r → Bracket (D.val.map d) (u j) (v (j-1)) (v (j+1))) :
    G.span l a s ≤ (G.tokens i (a-2) (s+4) D).card ∧
    ∀ z, G.low n isX i a s ≤ z → z ≤ G.high n isX i a s →
      (G.low n isX l 0 r : ℤ) ≤ countGE (D.val.map d) z ∧
        countGE (D.val.map d) z ≤ (G.high n isX l 0 r : ℤ) := by
  obtain ⟨L, L₁, L₂, L₃, L₄⟩ := hc (a-2) (by omega) (by omega)
  obtain ⟨U, U₁, U₂, U₃, U₄⟩ := hc (a+s+1) (by omega) (by omega)
  constructor
  · have hL := T.count_in_window (a := a-2) (s := s+4) hi (by omega) (by omega)
      (by omega) (hu (a-2) (by omega)) L₁ L₂
    have hU := T.count_in_window (a := a-2) (s := s+4) hi (by omega) (by omega)
      (by omega) (hu (a+s+1) (by omega)) U₁ U₂
    have sides := T.count_sides hl ha hs hr hv (L := L) (U := U) ⟨L₃,L₄⟩ ⟨U₃,U₄⟩
    have width := T.width_grade (a := a) hl hs (by omega)
    have tokens := T.count_tokens (a := a-2) (s := s+4) hi (by omega) (by omega) hd
    omega
  · intro z hz₁ hz₂
    have hL := T.in_row (j := a-2) (C := L) hl (by omega) (by omega) hv ⟨L₃,L₄⟩
    have hU := T.in_row (j := a+s+1) (C := U) hl (by omega) (by omega) hv ⟨U₃,U₄⟩
    have left := T.separated i (a-2) 1 a s hi (by omega) hs (by omega) (by omega)
    have right := T.separated i a s (a+s+1) 1 hi hs (by omega) (by omega) (by omega)
    have h₁ := hu (a-2) (by omega)
    have h₂ := hu (a+s+1) (by omega)
    cases hx : isX i
    · have e₁ := left.2 hx
      have e₂ := right.2 hx
      have a₁ := counts_decrease (D.val.map d) (show u (a-2) + 1 ≤ z by omega)
      have a₂ := counts_decrease (D.val.map d) (show z ≤ u (a+s+1) by omega)
      omega
    · have e₁ := left.1 hx
      have e₂ := right.1 hx
      have a₁ := counts_decrease (D.val.map d) (show z ≤ u (a-2) by omega)
      have a₂ := counts_decrease (D.val.map d) (show u (a+s+1) + 1 ≤ z by omega)
      omega

namespace ContactData

variable (C : G.ContactData n d R S isX x y) (B : Brackets h r d R S x y)
include C B

private theorem up_estimates (i a s : ℕ) (hi : i+2 < h) (ha : 3 ≤ a)
    (hs : 0 < s) (hr : a+s+3 ≤ r) :
    G.span i a s ≤ (G.tokens (i+1) (a-2) (s+4) S).card ∧
    ∀ z, G.low n isX (i+1) a s ≤ z → z ≤ G.high n isX (i+1) a s →
      (G.low n isX i 0 r : ℤ) ≤ countGE (S.val.map d) z ∧
        countGE (S.val.map d) z ≤ (G.high n isX i 0 r : ℤ) := by
  apply C.tokens.interface (u := y i) (v := x i) (by omega) (by omega) ha hs hr
  · rw [C.tokens.up (i+1) (by omega)]
    exact Finset.subset_union_left
  · exact fun j => C.second i j (by omega)
  · exact fun j => C.first i j (by omega)
  · exact fun j => B.second i j (by omega)

private theorem down_estimates (i a s : ℕ) (hi : i+2 < h) (ha : 3 ≤ a)
    (hs : 0 < s) (hr : a+s+3 ≤ r) :
    G.span (i+2) a s ≤ (G.tokens (i+1) (a-2) (s+4) R).card ∧
    ∀ z, G.low n isX (i+1) a s ≤ z → z ≤ G.high n isX (i+1) a s →
      (G.low n isX (i+2) 0 r : ℤ) ≤ countGE (R.val.map d) z ∧
        countGE (R.val.map d) z ≤ (G.high n isX (i+2) 0 r : ℤ) := by
  apply C.tokens.interface (u := x (i+1)) (v := y (i+1)) (by omega) hi ha hs hr
  · rw [C.tokens.down (i+1) (by omega)]
    exact Finset.subset_union_right
  · exact fun j => C.first (i+1) j hi
  · exact fun j => C.second (i+1) j hi
  · exact fun j => B.first (i+1) j hi

/-- The enlarged window has at least one occurrence of the required
type per grade of the corresponding neighboring window. -/
theorem supply : G.Supply := by
  intro i a s hi ha hs hr
  rw [C.tokens.up (i+1) (by omega), C.tokens.down (i+1) (by omega)]
  exact ⟨(C.up_estimates B i a s hi ha hs hr).1, (C.down_estimates B i a s hi ha hs hr).1⟩

/-- At every grade of an interior window the two counts lie on
disjoint neighboring rows, in the order dictated by the path. -/
theorem sign (i a s z : ℕ) (hi : i+2 < h) (ha : 3 ≤ a) (hs : 0 < s) (hr : a+s+3 ≤ r)
    (hl : G.low n isX (i+1) a s ≤ z) (hu : z ≤ G.high n isX (i+1) a s) :
    (isX (i+1) = true → countGE (S.val.map d) z < countGE (R.val.map d) z) ∧
    (isX (i+1) = false → countGE (R.val.map d) z < countGE (S.val.map d) z) := by
  have up := (C.up_estimates B i a s hi ha hs hr).2 z hl hu
  have down := (C.down_estimates B i a s hi ha hs hr).2 z hl hu
  have order := C.later i 0 r 0 r hi (by omega) (by omega) (by omega) (by omega)
  have alt := C.tokens.alt i (by omega)
  constructor
  · intro hx
    have hy : isX i = false := by cases e : isX i <;> simp_all
    have hlt := order.2 hy
    omega
  · intro hx
    have hy : isX i = true := by cases e : isX i <;> simp_all
    have hlt := order.1 hy
    omega

end ContactData
end BDR.OrderedGrid.Grid
