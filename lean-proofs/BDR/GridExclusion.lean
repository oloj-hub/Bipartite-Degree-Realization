import BDR.GridFailure
import BDR.GridLifting
import BDR.GridSubsequence

/-!
# Excluding small multiples by the two sequences

A suitable subsequence supplies an integral correction on just one
vertex of the suffix. Multiples of the generator numerator and the
suffix gcd handle all representations of the same restricted phase.
-/

namespace BDR.Sharp

open Finset

variable {P Q B X D₀ : ℝ} {r E : ℕ}

private theorem phase_bounds (hb : 64 ≤ B) (hx : 1 ≤ X) (hp : B^100*X ≤ P)
    (hpq : P ≤ Q) (hr : 0 < r) (hr' : (r : ℝ) ≤ B * X)
    (elo : (r : ℝ)*B^35 ≤ E) (ehi : (E : ℝ) ≤ (r : ℝ)*B^36*X)
    {a : ℝ} (alo : 1/(2*Q) ≤ |a|) (ahi : |a| ≤ B^32/P) :
    let η := (E : ℝ)/r * |a|
    100*B^28/Q ≤ η ∧ η ≤ 1/(64*B) ∧
      ∀ k : ℝ, Q^2 ≤ B*k → (E : ℝ) ≤ η * k / (10^4*B) := by
  have hb' : 0 < B := by linarith
  have hb1 : 1 ≤ B := by linarith
  have hx' : 0 < X := by linarith
  have hp' : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hq : 0 < Q := hp'.trans_le hpq
  have hrp : (0 : ℝ) < r := by positivity
  have el : B^35 ≤ (E : ℝ)/r := by rwa [le_div_iff₀ hrp, mul_comm]
  have eu : (E : ℝ)/r ≤ B^36*X := by
    rw [div_le_iff₀ hrp, mul_comm, ← mul_assoc]
    exact ehi
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans _ (mul_le_mul el alo (by positivity) (by positivity))
    have h2 : (200 : ℝ) ≤ B^7 := by
      exact le_trans (by nlinarith : (200:ℝ) ≤ B^2) (pow_le_pow_right₀ hb1 (by decide))
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ B^28 by positivity)]
  · apply le_trans (mul_le_mul eu ahi (abs_nonneg _) (by positivity)) _
    have hp1 : B^70*X ≤ P :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1 (by decide)) hx'.le).trans hp
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ B^69*X by positivity)]
  · intro k hk
    have hk' : 0 < k := pos_of_mul_pos_right
      (lt_of_lt_of_le (by positivity : 0 < Q^2) hk) hb'.le
    apply le_trans _ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left alo
        (by positivity : (0:ℝ) ≤ (E:ℝ)/r)) hk'.le) (by positivity : (0:ℝ) ≤ 10^4*B))
    have h2 : (20000:ℝ) ≤ B^3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) hb 3
      linarith
    have hn : 20000 * (r : ℝ) * B^2 ≤ Q := by
      calc
        _ ≤ 20000 * (B * X) * B^2 := by gcongr
        _ = 20000 * (B^3*X) := by ring
        _ ≤ B^3 * (B^3*X) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = B^6 * X := by ring
        _ ≤ B^100 * X := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hb1 (by decide)) hx'.le
        _ ≤ Q := hp.trans hpq
    have hnk : 20000 * (r : ℝ) * Q * B ≤ k := by
      apply le_of_mul_le_mul_left _ hb'
      nlinarith [mul_le_mul_of_nonneg_right hn hq.le]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hnk (show (0:ℝ) ≤ E by positivity)]

variable {U F : Type*} [Fintype F] [Fintype U] [DecidableEq U]
  {L R : F → U} {p N : U → ℕ} {κ : F → ℝ} {d : F} {σ : U → ℤ}
  {θ : U → ℝ} {α : F → ℝ} {m : ℕ}

/-- Dividing a selected total by m leaves a correction of alternating
sum divisible by the suffix gcd, with exactly the required phase. -/
private theorem sequence_factor {g : ℕ} (v : U) (σ : U → ℤ) (θ : U → ℝ)
    {τ z : ℤ} (hr : 0 < r) (hm : 0 < m) (hd : m * g * r ∣ E)
    (hτ : |(r:ℝ)*(σ v * θ v) - z| = τ * ((r:ℝ)*(σ v * θ v) - z)) :
    ∃ e' : U → ℤ, (∀ u, (if u = v then σ v * τ * E else 0) = (m : ℤ) * e' u) ∧
      ((g : ℤ) ∣ ∑ u, σ u * e' u) ∧
      Whole ((E : ℝ)/r * |(r:ℝ)*(σ v * θ v) - z| / m - ∑ u, θ u * e' u) := by
  obtain ⟨t,rfl⟩ := hd
  let e' : U → ℤ := fun u => if u = v then σ v * τ * g * r * t else 0
  refine ⟨e', ?_, ?_, ?_⟩
  · intro u
    by_cases h : u = v
    · simp [e', h]
      ring
    · simp [e', h]
  · refine ⟨σ v * σ v * τ * r * t, ?_⟩
    simp [e', mul_ite]
    ring
  · refine ⟨-(τ * (g : ℤ) * t * z), ?_⟩
    rw [hτ]
    simp [e', mul_ite]
    field_simp
    ring

variable {U' F' : Type*} [Fintype U'] [Fintype F'] [DecidableEq U']
  {L' R' : F' → U'} {p' : U' → ℕ} {κ' : F' → ℝ} {d' : F'} {σ' : U' → ℤ}
  {available : (U → ℤ) → (U → ℝ) → Prop}

omit [Fintype U] in
/-- The two sequences rule out every small multiple in the specified
range by supplying a correction on the suffix. -/
theorem GridSuffix.excluded (S : GridSuffix L R p κ d σ L' R' p' κ' d' σ')
    (T : GridTreeData L' R' p' κ' B Q d' σ')
    (G : GridDirection L R p κ B P d θ α m)
    (supply : GridSupplyBounds L R p N κ)
    (hD : 1 ≤ D₀) (hDX : D₀ ≤ X) (hP : B^100*X ≤ P) (hpq : P ≤ Q)
    (v : U') (incident : ∃ i, L' i = v ∨ R' i = v)
    (sequences : GridSequences σ (S.vertex v) B D₀ X available)
    (cost : ∀ e b, available e b → ∀ u, |(e u : ℝ)| ≤ b u)
    (none : ∀ e b, available e b → ¬ GridTrade L R p N B e b) :
    ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ B*D₀ → ∀ z : ℤ,
      1/(2*Q) ≤ |(r : ℝ) * (σ (S.vertex v) * θ (S.vertex v)) - z| →
        |(r : ℝ) * (σ (S.vertex v) * θ (S.vertex v)) - z| ≤ B^32/P → False := by
  intro r hr hr' z alo ahi
  let a := (r : ℝ) * (σ (S.vertex v) * θ (S.vertex v)) - z
  have choice : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ |a| = τ * a := by
    rcases le_total 0 a with h | h
    · exact ⟨1,.inl rfl, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,.inr rfl, by simp [abs_of_nonpos h]⟩
  obtain ⟨τ,ht,hτ⟩ := choice
  obtain ⟨n,seq,hn,hs,ha⟩ := sequences τ ht
  let g := univ.gcd p'
  have hb : 0 < B := by linarith [T.big]
  obtain ⟨hg,hg'⟩ := T.toTreeSpan.gcd_bound
  have kpos : 0 < m * g * r := Nat.mul_pos (Nat.mul_pos G.pos hg) hr
  have ksmall : ((m * g * r : ℕ) : ℝ) ≤ 16 * B^2 * r := by
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul G.small.le hg'.le (by positivity) (by positivity)
  obtain ⟨I,hI,elo,ehi⟩ := sequence_multiple T.big hr' hr kpos ksmall hn hs
  let E := ∑ i ∈ I, seq i
  let e : U → ℤ := fun u => if u = S.vertex v then σ (S.vertex v) * τ * E else 0
  let b : U → ℝ := fun u => if u = S.vertex v then E else 0
  have hav : available e b := ha I
  apply none _ _ hav
  apply S.lift_trade e b
  · intro u off
    simp [e, b, Ne.symm (off v)]
  obtain ⟨hM,hM'⟩ := S.mass T G
  obtain ⟨lo,hi,pay⟩ := phase_bounds T.big (hD.trans hDX) hP hpq hr
    (hr'.trans (mul_le_mul_of_nonneg_left hDX hb.le)) elo ehi alo ahi
  apply phase_trade T (S.supply supply) hb hM hM'.le lo hi (fun u => cost e b hav (S.vertex u))
  · intro u hu
    have h : u = v := by
      by_contra ne
      simp [b, ne] at hu
    subst u
    obtain ⟨i, in_v⟩ := incident
    refine ⟨i,in_v,?_⟩
    simpa [b, E] using pay _ (T.hcap i)
  · obtain ⟨e',he',div,target⟩ := sequence_factor v (fun u => σ (S.vertex u))
      (fun u => θ (S.vertex u)) (τ := τ) (z := z) hr G.pos hI hτ
    refine S.compatible T G (e' := e') ?_ (by simpa only [S.sign] using div) target
    intro u
    simpa [e, E] using he' u

end BDR.Sharp
