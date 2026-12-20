import BDR.GridHighLabels

/-!
# Translating the grouped labels into high path estimates

The two margins of T/10 in each label comparison allow the gain
to grow and the supply to shrink during grouping. After absorbing
these factors all the comparisons are between the actual gains,
supplies and capacities.
-/

namespace BDR.Sharp.Trajectory.HighConfig

variable {n H q T : ℕ} {G : MarkedGrid n H q}
    {h row high : ℕ → ℕ} {pair : ℕ → Finset ℕ} {S I : Finset ℕ}
    {Z : HighConfig h row high pair S I} {P : Plan}

namespace Grouped

variable {x y : Tag T} {p N p' N' e : ℕ}

theorem lower (g : Grouped T p N x) (h : T * e ≤ gain x) :
    radix T^e ≤ (p : ℝ) := by
  rw [radix, ← pow_mul]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans g.gainLo

theorem upper (g : Grouped T p N x) (h : gain x + T/10 ≤ T*e) :
    (p : ℝ) ≤ radix T^e := by
  rw [radix, ← pow_mul]
  have hg := g.gainHi
  rw [← pow_add, add_comm] at hg
  exact_mod_cast hg.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)

theorem supply (g : Grouped T p N x) (h : T*e + T/10 ≤ count x) :
    radix T^e ≤ (N : ℝ) := by
  rw [radix, ← pow_mul]
  have hs := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans g.countLo
  rw [add_comm, pow_add] at hs
  exact_mod_cast Nat.le_of_mul_le_mul_left hs (by positivity)

theorem compare (g : Grouped T p N x) (g' : Grouped T p' N' y)
    (h : gain y + 2*(T/10) ≤ T*e + count x) :
    (p' : ℝ) ≤ radix T^e * N := by
  rw [radix, ← pow_mul]
  have hs : 2^(gain y + 2*(T/10)) ≤ 2^(T*e) * (2^(T/10) * N) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (by rw [pow_add]; exact Nat.mul_le_mul_left _ g.countLo)
  rw [show gain y + 2*(T/10) = T/10 + (T/10 + gain y) by omega, pow_add, pow_add,
    mul_left_comm (2^(T*e))] at hs
  exact_mod_cast g'.gainHi.trans (Nat.le_of_mul_le_mul_left hs (by positivity))

theorem loss {p N : ℕ → ℕ} {i j : ℕ}
    (g : Grouped T (p i) (N i) x) (g' : Grouped T (p j) (N j) y)
    (h : Plan.Loss T e x y) :
    (p i : ℝ) * p j ≤ radix T^e * cap p N i j := by
  have h1 : 1 ≤ radix T^e := one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have h0 : 0 ≤ radix T^e := zero_le_one.trans h1
  unfold cap
  rw [mul_min_of_nonneg _ _ h0, mul_min_of_nonneg _ _ h0]
  refine le_min (le_mul_of_one_le_left (by positivity) h1) (le_min ?_ ?_)
  · rw [mul_left_comm (radix T^e)]
    exact mul_le_mul_of_nonneg_left (g.compare g' h.2) (by positivity)
  · rw [mul_comm (p i : ℝ), mul_left_comm (radix T^e)]
    exact mul_le_mul_of_nonneg_left (g'.compare g h.1) (by positivity)

end Grouped

namespace Ordered

private theorem margin (_W : Ordered Z P T G) (_ht : 4096 ≤ T) :
    (T^4 : ℝ) ≤ Z.allowance T := by
  have h1 : 1 ≤ radix T := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hx : (T:ℝ) ≤ radix T := by
    unfold radix
    exact_mod_cast (Nat.lt_two_pow_self (n := T)).le
  exact (pow_le_pow_left₀ (by positivity) hx 4).trans
    (pow_le_pow_right₀ h1 (by unfold ρ; omega))

private theorem size_bound (W : Ordered Z P T G) (ht : 4096 ≤ T) :
    ((P.len+2 : ℕ) : ℝ) ≤ Z.allowance T := by
  have hs : P.len + 2 ≤ T^4 := by
    have := W.valid.length
    have h1 := Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 2 ≤ 4)
    nlinarith
  exact (show ((P.len+2 : ℕ):ℝ) ≤ (T^4:ℝ) by exact_mod_cast hs).trans (W.margin ht)

private theorem upper_bound (W : Ordered Z P T G) (ht : 4096 ≤ T)
    (i : ℕ) (hi : i < P.len+3) : W.p i ≤ 2^⌈Z.allowance T⌉₊ := by
  have hg := (W.grouped i hi).gainHi
  rw [← pow_add] at hg
  apply hg.trans
  apply Nat.pow_le_pow_right (by decide)
  have hw : T^4 ≤ ⌈Z.allowance T⌉₊ := by
    exact_mod_cast (W.margin ht).trans (Nat.le_ceil _)
  apply le_trans _ hw
  have hcode : gain (W.tag i) < T^3+2 := (W.tag i).2.1.isLt
  have h3 := Nat.le_pow (by decide : 0 < 3) (a := T)
  rw [pow_succ T 3]
  have := Nat.mul_le_mul_left (T^3) (by omega : 4 ≤ T)
  omega

private theorem high_bound (W : Ordered Z P T G) (i : ℕ) (hi : i ≤ P.len) :
    radix T^Z.highExp ≤ (W.p i : ℝ) ∧ radix T^Z.highExp ≤ (W.N i : ℝ) := by
  have v := W.vertex i (by omega)
  have g := W.grouped i (by omega)
  rw [← W.valid.hHigh]
  exact ⟨g.lower (v.highGain hi), g.supply (v.highCount hi)⟩

private theorem lower_bound (W : Ordered Z P T G) (i : ℕ) (hi : i < P.len+3) :
    radix T^Z.gainExp ≤ (W.p i : ℝ) := by
  rcases le_or_gt i P.len with le | gt
  · have h1 : 1 ≤ radix T := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    have h := (Z.path_bounds W.inc W.gap).1
    exact (pow_le_pow_right₀ h1 (by unfold gainExp; omega : Z.gainExp ≤ Z.highExp)).trans
      (W.high_bound i le).1
  · rw [← W.valid.hLow]
    exact (W.grouped _ hi).lower ((W.vertex _ hi).anchorGain gt)

private theorem path_edge (W : Ordered Z P T G) (i : ℕ) (hi : i < P.len) :
    P.Edge T (i+1) (W.tag i) (W.tag (i+1)) := by
  have e := W.edge (i+1) (by omega) (by omega)
  have h := hi.ne
  simpa [Plan.parent, h] using e

private theorem path_test (W : Ordered Z P T G) (i : ℕ) (hi : i < P.len) :
    HighEdge Z T W.p W.N i (i+1) := by
  obtain ⟨a,b⟩ := W.high_bound i hi.le
  obtain ⟨c,d⟩ := W.high_bound (i+1) hi
  exact ⟨a,c,b,d,(W.grouped i (by omega)).compare (W.grouped (i+1) (by omega))
    (by simpa [Nat.mul_comm T 2] using (W.path_edge i hi).prev hi)⟩

private theorem anchor_small (W : Ordered Z P T G) :
    (W.p (P.len+1) : ℝ) ≤ radix T^(h Z.anchor+3) := by
  rw [← W.valid.hAnchor]
  exact (W.grouped _ (by omega)).upper ((W.vertex _ (by omega)).anchorBound rfl)

private theorem anchor_less (W : Ordered Z P T G) (i : ℕ) (hi : i ≤ P.len) :
    W.p (P.len+1) ≤ W.p i ∧ W.p (P.len+1) ≤ W.N i := by
  have h1 : 1 ≤ radix T := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have h := W.anchor_small.trans (pow_le_pow_right₀ h1 (Z.path_bounds W.inc W.gap).1)
  obtain ⟨hp,hn⟩ := W.high_bound i hi
  exact_mod_cast And.intro (h.trans hp) (h.trans hn)

private theorem return_cap (W : Ordered Z P T G) (i w : ℕ) (hi : i < P.d)
    (hw : W.p w ≤ W.p P.qpos) :
    (W.p w : ℝ) * W.p 0 ≤ cap W.p W.N i (i+1) := by
  have hd := W.valid.distinguished
  have hs := W.valid.suffix
  have hx : (W.p w : ℝ) ≤ radix T^P.ref := by
    have hq := W.valid.refPos
    apply le_trans (by exact_mod_cast hw : (W.p w : ℝ) ≤ W.p P.qpos)
    exact (W.grouped _ (by omega)).upper ((W.vertex _ (by omega)).refBound (by omega) rfl)
  have hy := (W.grouped 0 (by omega)).upper ((W.vertex _ (by omega)).endBound rfl)
  have h1 : 1 ≤ radix T := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have h0 : 0 ≤ radix T := zero_le_one.trans h1
  have bound (j : ℕ) (hj : j ≤ P.d) :
      radix T^P.lift ≤ (W.p j : ℝ) ∧ radix T^P.lift ≤ (W.N j : ℝ) := by
    have g := W.grouped j (by omega)
    have v := W.vertex j (by omega)
    exact ⟨g.lower (v.returnGain hj (by omega)), g.supply (v.returnCount hj (by omega))⟩
  apply (mul_le_mul hx hy (by positivity) (by positivity)).trans
  obtain ⟨a,b⟩ := bound i hi.le
  obtain ⟨c,d⟩ := bound (i+1) hi
  apply le_trans _ (cap_floor (by positivity) a c b d)
  rw [← pow_add, ← pow_mul, mul_comm P.lift]
  exact pow_le_pow_right₀ h1 (W.valid.returnCap (by omega))

/-- The local gain, count and loss tests suffice for all numerical
hypotheses in the two rooted trees. -/
theorem estimates (W : Ordered Z P T G) (ht : 4096 ≤ T) : Estimates W := by
  have hd := W.valid.distinguished
  have hs := W.valid.suffix
  refine ⟨W.size_bound ht,W.upper_bound ht,W.lower_bound,W.path_test,W.anchor_small,?_,?_,?_,
    W.anchor_less _ W.valid.attach,fun i hi => (W.anchor_less i hi).1,W.return_cap⟩
  · exact ((W.grouped _ (by omega)).upper ((W.vertex _ (by omega)).endBound rfl)).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) W.valid.hTop)
  · have h := (W.edge (P.len+2) (by omega) (by omega)).anchorLoss rfl
    have eq : P.parent (P.len+2) = P.len+1 := by simp [Plan.parent]
    rw [eq, W.valid.hK] at h
    exact Grouped.loss (W.grouped _ (by omega)) (W.grouped _ (by omega)) h
  · have h := (W.path_edge P.d (by omega)).special rfl
    rw [W.valid.hRho] at h
    exact Grouped.loss (W.grouped _ (by omega)) (W.grouped _ (by omega)) h

end Ordered
end BDR.Sharp.Trajectory.HighConfig
