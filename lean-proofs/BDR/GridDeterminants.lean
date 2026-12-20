import BDR.GridDifferences
import BDR.GridErrorDefs

/-!
# Determinant tests

If two points on the line of slope α have small signed errors from
integer heights then the determinant of their abscissae and errors
is integral. The error estimates can force this integer to vanish.
A positive and a negative abscissa with errors of the same strict
sign give linearly independent vectors, so no nonzero third vector
can have vanishing determinant with both.
-/

namespace BDR.Sharp
open Finset
noncomputable section

namespace Determinant

variable {α x y z e f g s : ℝ}

theorem zero (hx : Whole x) (hy : Whole y) (he : Whole (α*x-e))
    (hf : Whole (α*y-f)) (small : |x| * |f| + |y| * |e| < 1) : x*f = y*e := by
  have h : Whole (x*f-y*e) := by
    rw [show x*f-y*e = y*(α*x-e) - x*(α*y-f) by ring]
    exact (hy.mul he).sub (hx.mul hf)
  have lt : |x*f-y*e| < 1 := by
    apply lt_of_le_of_lt (abs_sub _ _) _
    rwa [abs_mul, abs_mul]
  exact sub_eq_zero.mp (h.small lt)

theorem independent (hx : 0 < x) (hy : y < 0) (he : s*e < 0) (hf : s*f < 0) :
    x*f ≠ y*e := by
  intro h
  have l : x*(s*f) < 0 := mul_neg_of_pos_of_neg hx hf
  have r : 0 < y*(s*e) := mul_pos_of_neg_of_neg hy he
  have eq : x*(s*f) = y*(s*e) := by
    rw [mul_left_comm x s f, h, mul_left_comm y s e]
  exact (l.trans r).ne eq

theorem third (hx : Whole x) (hy : Whole y) (hz : Whole z)
    (he : Whole (α*x-e)) (hf : Whole (α*y-f)) (hg : Whole (α*z-g))
    (ne : x*f ≠ y*e) (nz : z ≠ 0)
    (smallx : |x| * |g| + |z| * |e| < 1) (smally : |y| * |g| + |z| * |f| < 1) : False := by
  have eqx := zero hx hz he hg smallx
  have eqy := zero hy hz hf hg smally
  apply ne
  apply mul_left_cancel₀ nz
  calc
    z*(x*f) = x*(z*f) := by ring
    _ = y*(z*e) := by rw [← eqy, ← eqx]; ring
    _ = z*(y*e) := by ring

end Determinant

/-- The phase adjustment in the signed-error lemma satisfies exactly
the gcd congruence used in the packet test. -/
theorem packet_congruence (x : ℝ) (l g : ℕ) (b : ℤ) (positive : 0 < g) :
    Whole (((l : ℝ)*x - ((l : ℝ)*x - b/g)) * g) := by
  have hg : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr positive).ne'
  rw [sub_sub_cancel, div_mul_cancel₀ _ hg]
  exact Whole.ofInt _

theorem enough_after_discards {N B : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {s : Finset I} (pos : 0 < B) (few : (univ \ s).card ≤ B^130) (many : 10*B^130 ≤ N) :
    4*(univ \ s).card < N := by
  have hp : 0 < B^130 := Nat.pow_pos pos
  omega

variable {I U : Type*} [Fintype I] [DecidableEq I] {v : I → U} {a : I → ℤ}
  {σ : U → ℤ} {X₀ X Y α : ℝ} {s : Finset I} {w : I → ℝ} {N M : ℕ} {u : U}

/-- N entries of each sign at one vertex, of magnitude at most Y. -/
def SignEntries (v : I → U) (a : I → ℤ) (u : U) (Y : ℝ) (N : ℕ) : Prop :=
  ∃ f g : Fin N ↪ I, ∀ j, v (f j) = u ∧ v (g j) = u ∧
    0 < (a (f j) : ℝ) ∧ (a (g j) : ℝ) < 0 ∧
    |(a (f j) : ℝ)| ≤ Y ∧ |(a (g j) : ℝ)| ≤ Y

/-- Pairs of alternatives. Each list uses different indices. The two
members of a pair belong to the same vertex. -/
def PairEntries (v : I → U) (a : I → ℤ) (X : ℝ) (N : ℕ) : Prop :=
  ∃ f g : Fin N ↪ I, ∀ j, v (f j) = v (g j) ∧
    0 < |(a (f j) : ℝ) - a (g j)| ∧ |(a (f j) : ℝ) - a (g j)| ≤ X

namespace GridSmallErrors

variable (h : GridSmallErrors v a σ X₀ s α w)
include h

/-- At least half of the indices still have both entries. Each list
spends at most 100, so one surviving pair costs at most 400/N. -/
theorem select (f g : Fin N ↪ I) (few : 4*(univ \ s).card < N) :
    ∃ j : Fin N, f j ∈ s ∧ g j ∈ s ∧ (N : ℝ) * (w (f j) + w (g j)) ≤ 400 := by
  let keep := univ.filter (fun j => f j ∈ s ∧ g j ∈ s)
  let missed (l : Fin N ↪ I) := univ.filter (fun j => l j ∉ s)
  have bad (l : Fin N ↪ I) : (missed l).card ≤ (univ \ s).card :=
    card_le_card_of_injOn l (fun j hj =>
      mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩) l.injective.injOn
  have small : (univ \ keep).card ≤ (univ \ s).card + (univ \ s).card := by
    apply le_trans _ ((card_union_le _ _).trans (Nat.add_le_add (bad f) (bad g)))
    apply card_le_card
    intro j hj
    have miss := (mem_sdiff.mp hj).2
    simp only [keep, mem_filter, mem_univ, true_and] at miss
    simp only [missed, mem_union, mem_filter, mem_univ, true_and]
    exact not_and_or.mp miss
  have many : N < 2*keep.card := by
    have htotal := card_sdiff_add_card_eq_card (subset_univ keep)
    rw [card_univ, Fintype.card_fin] at htotal
    omega
  have budget (l : Fin N ↪ I) (hl : ∀ i ∈ keep, l i ∈ s) :
      ∑ i ∈ keep, w (l i) ≤ 100 := by
    rw [← sum_image l.injective.injOn]
    exact (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hl)
      (fun i _ _ => h.pos i)).trans h.total
  have p := budget f (fun _ h => (mem_filter.mp h).2.1)
  have q := budget g (fun _ h => (mem_filter.mp h).2.2)
  obtain ⟨j,hj,minimal⟩ := keep.exists_min_image (fun i => w (f i) + w (g i))
    (card_pos.mp (by omega))
  have sum := sum_le_sum minimal
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at sum
  refine ⟨j, (mem_filter.mp hj).2.1, (mem_filter.mp hj).2.2, ?_⟩
  have le : (N : ℝ) ≤ 2*(keep.card : ℝ) := by exact_mod_cast many.le
  have bound := mul_le_mul_of_nonneg_right le (add_nonneg (h.pos (f j)) (h.pos (g j)))
  nlinarith only [p, q, sum, bound]

private theorem both (lists : SignEntries v a u Y N)
    (few : 4*(univ \ s).card < N) (top : Y ≤ X₀) :
    ∃ x y e f : ℝ, Whole x ∧ Whole y ∧ Whole (α*x-e) ∧ Whole (α*y-f) ∧
      x*f ≠ y*e ∧ |x| ≤ Y ∧ |y| ≤ Y ∧ (N : ℝ) * (|e| + |f|) ≤ 400 := by
  obtain ⟨p, q, good⟩ := lists
  obtain ⟨i, hp, hq, low⟩ := h.select p q few
  obtain ⟨left, right, xp, yn, sx, sy⟩ := good i
  obtain ⟨e, ex, neg, eu⟩ := h.single (p i) hp (abs_pos.mpr xp.ne') (sx.trans top)
  obtain ⟨f, ey, neg', fu⟩ := h.single (q i) hq (abs_pos.mpr yn.ne) (sy.trans top)
  rw [left] at neg
  rw [right] at neg'
  exact ⟨_, _, e, f, Whole.ofInt _, Whole.ofInt _, ex, ey,
    Determinant.independent xp yn neg neg', sx, sy,
    (mul_le_mul_of_nonneg_left (add_le_add eu fu) (Nat.cast_nonneg _)).trans low⟩

/-- The one-vertex test. The factor 1000 suffices in place of B². -/
theorem one_vertex (lists : SignEntries v a u Y N) (few : 4*(univ \ s).card < N)
    (top : Y ≤ X₀) (many : 1000*Y ≤ N) : False := by
  obtain ⟨x,y,e,f,hx,hy,he,hf,ne,bx,by',budget⟩ := h.both lists few top
  apply ne
  apply Determinant.zero hx hy he hf
  have l := mul_le_mul_of_nonneg_right bx (abs_nonneg f)
  have r := mul_le_mul_of_nonneg_right by' (abs_nonneg e)
  have b := mul_le_mul_of_nonneg_right many (add_nonneg (abs_nonneg e) (abs_nonneg f))
  nlinarith only [l,r,b,budget]

/-- Both the two-vertex and packet tests use a third integer argument
whose absolute error is small on the scale of the signed entries. -/
theorem third_vector {z g : ℝ} (lists : SignEntries v a u Y N) (few : 4*(univ \ s).card < N)
    (top : Y ≤ X₀) (many : 1000 * |z| ≤ N)
    (hz : Whole z) (nz : z ≠ 0) (hg : Whole (α*z-g)) (err : Y * |g| ≤ 1/2) : False := by
  obtain ⟨x,y,e,f,hx,hy,he,hf,ne,bx,by',budget⟩ := h.both lists few top
  have b := mul_le_mul_of_nonneg_right many (add_nonneg (abs_nonneg e) (abs_nonneg f))
  refine Determinant.third hx hy hz he hf hg ne nz ?_ ?_
  · have l := mul_le_mul_of_nonneg_right bx (abs_nonneg g)
    nlinarith only [l,b,budget,err,mul_nonneg (abs_nonneg z) (abs_nonneg f)]
  · have l := mul_le_mul_of_nonneg_right by' (abs_nonneg g)
    nlinarith only [l,b,budget,err,mul_nonneg (abs_nonneg z) (abs_nonneg e)]

/-- The two list lengths are crossed. Small single errors are multiplied
by the size of a difference and conversely. -/
theorem two_vertices (lists : SignEntries v a u Y N) (pairs : PairEntries v a X M)
    (few : 4*(univ \ s).card < N) (few' : 4*(univ \ s).card < M)
    (top : Y ≤ X₀) (top' : X ≤ X₀) (many : 1000*X ≤ N) (many' : 1000*Y ≤ M) : False := by
  obtain ⟨p,q,good⟩ := pairs
  obtain ⟨j,hp,hq,low⟩ := h.select p q few'
  obtain ⟨eq,ne,bound⟩ := good j
  obtain ⟨g,hg,small⟩ := h.pair _ hp _ hq eq ne (bound.trans top')
  have hz := (Whole.ofInt (a (p j))).sub (Whole.ofInt (a (q j)))
  apply h.third_vector lists few top
    ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 1000)).trans many)
    hz (abs_pos.mp ne) hg
  have l := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg M)
  have r := mul_le_mul_of_nonneg_right many' (abs_nonneg g)
  nlinarith only [l, r, low]

variable {F : Type*} [Fintype F] [Fintype U] {L R : F → U}
  {p : U → ℕ} {κ : F → ℝ} {B P Q D₀ W ℓ : ℝ} {d : F} {o t : U} {θ : U → ℝ}
  {available : (U → ℤ) → (U → ℝ) → Prop}

omit h in
private theorem packet_error (big : 64 ≤ B) (pos : 0 < P) :
    P/B^400 * (B^5 * (10^4 * B^28 / P)) ≤ 1/2 := by
  have bp : 0 < B := by linarith
  have enough : 2 * (10:ℝ)^4 ≤ B^367 :=
    (show (2:ℝ)*10^4 ≤ 64^3 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) big _).trans
        (pow_le_pow_right₀ (by linarith) (by decide)))
  calc
    _ = 10^4 / B^367 := by field_simp
    _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- Reversible packets give the third vector via the phase at the
anchor. The final congruence records that α differs from ℓ times
that phase by a rational with denominator dividing the common gcd. -/
theorem reversible_packets (lists : SignEntries v a u Y N)
    (few : 4*(univ \ s).card < N) (top : Y ≤ X₀) (small : X₀ ≤ P/B^400)
    (many : 1000*W ≤ N)
    (fail : GridFailure L R p κ σ B B P Q D₀ o t available θ)
    (diff : GridDifferences σ B W X available)
    (tree : GridTreeData L R p κ B P d σ)
    (hx : 1 ≤ X) (width : W ≤ X) (hP : B^100*X ≤ P) (hp : (p o : ℝ) = P)
    (incident : ∀ u, ∃ i, L i = u ∨ R i = u)
    (integer : Whole ℓ) (nonneg : 0 ≤ ℓ) (limit : ℓ ≤ B^5)
    (common : Whole ((ℓ * (σ o * θ o) - α) * (univ.gcd p : ℕ))) : False := by
  obtain ⟨q,ne,bound,dvd,z,lo,hi⟩ :=
    fail.phase_difference diff tree tree.big le_rfl hx width hP hp incident
  let e := (q : ℝ) * (σ o * θ o) - z
  have pos := tree.pos
  have low : 0 ≤ e := (show 0 ≤ 1/P by positivity).trans lo
  have whole : Whole ((ℓ * (σ o * θ o) - α) * (q : ℝ)) := by
    obtain ⟨x, hx⟩ := dvd
    rw [hx, Int.cast_mul, Int.cast_natCast, ← mul_assoc]
    exact common.mul (Whole.ofInt x)
  have hg : Whole (α * (q : ℝ) - ℓ * e) := by
    convert (integer.mul (Whole.ofInt z)).sub whole using 1
    unfold e
    ring
  apply h.third_vector lists few top
    ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 1000)).trans many)
    (Whole.ofInt q) (by exact_mod_cast ne) hg
  have bp : 0 < B := by linarith [tree.big]
  have upper : |ℓ * e| ≤ B^5 * (10^4 * B^28 / P) := by
    rw [abs_of_nonneg (mul_nonneg nonneg low)]
    exact mul_le_mul limit hi low (by positivity)
  exact (mul_le_mul (top.trans small) upper (abs_nonneg _) (by positivity)).trans
    (packet_error tree.big tree.pos)

end GridSmallErrors
end
end BDR.Sharp
