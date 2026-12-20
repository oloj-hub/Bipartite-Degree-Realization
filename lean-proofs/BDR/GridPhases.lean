import BDR.GridRoundingDefs
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Short dual vectors on an oriented tree

Orient the edges from the terminal vertex of the path towards the other
vertices. Two induction principles describe the required traversals.
The first goes from the distinguished edge back to the terminal vertex.
The second traverses the whole rooted tree in the forward direction.
This formulation applies unchanged to the suffix.
-/

namespace BDR.Sharp
open Finset
noncomputable section

variable {U F : Type*} {L R : F → U} {p : U → ℕ} {κ : F → ℝ} {B A : ℝ}
  {d : F} {θ ψ : U → ℝ} {α β : F → ℝ}

/-- Being zero modulo one. -/
def Whole (x : ℝ) : Prop := ∃ k : ℤ, x = k

namespace Whole
variable {x y : ℝ}

lemma ofInt (i : ℤ) : Whole (i : ℝ) := ⟨i, rfl⟩
lemma ofNat (i : ℕ) : Whole (i : ℝ) := ⟨i, by simp⟩

lemma sub (a : Whole x) (b : Whole y) : Whole (x - y) := by
  obtain ⟨i, rfl⟩ := a
  obtain ⟨j, rfl⟩ := b
  exact ⟨i-j, by simp⟩

lemma add (a : Whole x) (b : Whole y) : Whole (x + y) := by
  obtain ⟨i, rfl⟩ := a
  obtain ⟨j, rfl⟩ := b
  exact ⟨i+j, by simp⟩

lemma mul (a : Whole x) (b : Whole y) : Whole (x * y) := by
  obtain ⟨i, rfl⟩ := a
  obtain ⟨j, rfl⟩ := b
  exact ⟨i*j, by simp⟩

lemma small (a : Whole x) (h : |x| < 1) : x = 0 := by
  obtain ⟨i, rfl⟩ := a
  rw [← Int.cast_abs] at h
  have hi : |i| < 1 := by exact_mod_cast h
  have : i = 0 := by rw [abs_lt] at hi; omega
  simp [this]

lemma gcd {i j : ℕ} (a : Whole (x * i)) (b : Whole (x * j)) :
    Whole (x * Nat.gcd i j) := by
  have e : (↑(Nat.gcd i j) : ℝ) =
      i * (Nat.gcdA i j : ℝ) + j * (Nat.gcdB i j : ℝ) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab i j
  rw [e, mul_add, ← mul_assoc, ← mul_assoc]
  exact (a.mul (ofInt _)).add (b.mul (ofInt _))
end Whole

/-- Numerators at an edge are integers for all dual vectors. -/
lemma GridDual.whole (h : GridDual L R p θ α) (i : F) :
    Whole (α i * (p (L i) : ℝ) * p (R i)) := by
  have he : Whole (α i - (θ (L i) + θ (R i))) := h.2 i
  have hl : Whole (θ (L i) * p (L i)) := h.1 _
  have hr : Whole (θ (R i) * p (R i)) := h.1 _
  convert (((he.mul (Whole.ofNat (p (L i)))).mul (Whole.ofNat (p (R i)))).add
    (hl.mul (Whole.ofNat (p (R i))))).add (hr.mul (Whole.ofNat (p (L i)))) using 1
  ring

lemma GridDual.sub_mul (h : GridDual L R p θ α) (k : GridDual L R p ψ β) (a b : ℤ) :
    GridDual L R p (fun u => a * θ u - b * ψ u) (fun i => a * α i - b * β i) := by
  constructor
  · intro u
    rw [_root_.sub_mul, mul_assoc, mul_assoc]
    exact ((Whole.ofInt a).mul (h.1 u)).sub ((Whole.ofInt b).mul (k.1 u))
  · intro i
    have hw := ((Whole.ofInt a).mul (show Whole _ from h.2 i)).sub
      ((Whole.ofInt b).mul (show Whole _ from k.2 i))
    change Whole _
    convert hw using 1
    ring

/-- The bounds and traversal order needed from (S2) and (S3). The
parameter B bounds both losses and the length of the path. A is the
lower bound on the gains, either P for the tree or Q for its suffix. -/
structure TreeSpan (L R : F → U) (p : U → ℕ) (κ : F → ℝ) (B A : ℝ) (d : F) where
  root : U
  big : 64 ≤ B
  pos : 0 < A
  gain : ∀ u, 0 < p u
  cap : ∀ i, A * p (R i) ≤ B * κ i
  loss : (p (L d) : ℝ) * p (R d) ≤ B * κ d
  gcd : (Nat.gcd (p (L d)) (p (R d)) : ℝ) < B
  forward : ∀ P : U → Prop, P root → (∀ i, P (L i) → P (R i)) → ∀ u, P u
  back : ∀ P : U → ℕ → Prop, P (L d) 0 →
    (∀ i j, A * p root ≤ κ i → P (R i) j → P (L i) (j+1)) →
    ∃ j : ℕ, (j : ℝ) ≤ B ∧ P root j

namespace TreeSpan

variable (T : TreeSpan L R p κ B A d)
include T

lemma cap_pos (i : F) : 0 < κ i := by
  have h := T.cap i
  have hp := T.gain (R i)
  have ha := T.pos
  have hb := T.big
  have h' : 0 < B * κ i := lt_of_lt_of_le (by positivity) h
  exact pos_of_mul_pos_right h' (by linarith)

/-- Follow the high-capacity tail of the path to the root. After scaling
by the root gain, the accumulated error is strictly less than one. -/
lemma root_whole (h : GridDual L R p θ α) (hs : GridShort κ (A / B^2) α)
    {q : ℕ} (hq : (q : ℝ) < B) (hstart : Whole (θ (L d) * q)) :
    Whole (θ T.root * q) := by
  have hb : 0 < B := by linarith [T.big]
  have ha := T.pos
  let P (u : U) (j : ℕ) := ∃ k : ℤ,
    B^2 * (p T.root : ℝ) * |θ u * q - k| ≤ (j : ℝ) * q
  obtain ⟨j, hj, k, hk⟩ := T.back P (by
    obtain ⟨k, he⟩ := hstart
    exact ⟨k, by simp [he]⟩) (by
    rintro i t hcap ⟨k, hk⟩
    obtain ⟨z, hz⟩ := h.2 i
    refine ⟨-k - z * q, ?_⟩
    have edge : B^2 * (p T.root : ℝ) * |α i| ≤ 1 := by
      have hh := (le_div_iff₀ (by positivity : 0 < B^2)).mp (hs i)
      apply le_of_mul_le_mul_left _ ha
      calc
        _ = A * p T.root * |α i| * B^2 := by ring
        _ ≤ κ i * |α i| * B^2 := by gcongr
        _ ≤ A * 1 := by simpa using hh
    have he : θ (L i) * q - ((-k - z * ↑q : ℤ) : ℝ) =
        α i * q - (θ (R i) * q - k) := by
      push_cast
      rw [← hz]
      ring
    rw [he]
    calc
      _ ≤ B^2 * p T.root * (|α i * q| + |θ (R i) * q - k|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ = B^2 * p T.root * |α i| * q + B^2 * p T.root * |θ (R i) * q - k| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ _)]
        ring
      _ ≤ 1 * (q : ℝ) + t * q := add_le_add (mul_le_mul_of_nonneg_right edge (by positivity)) hk
      _ = _ := by push_cast; ring)
  have herr : Whole ((θ T.root * q - k) * p T.root) := by
    rw [sub_mul, mul_right_comm]
    exact (Whole.mul (h.1 _) (Whole.ofNat q)).sub ((Whole.ofInt k).mul (Whole.ofNat _))
  have hsmall : |(θ T.root * q - k) * p T.root| < 1 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (p T.root) : (0 : ℝ) ≤ _)]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ B^2)
    rw [mul_one, mul_comm |θ T.root * q - k|, ← mul_assoc]
    exact hk.trans_lt ((mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (q : ℝ))).trans_lt
      (by rw [sq]; exact mul_lt_mul_of_pos_left hq hb))
  have hz := herr.small hsmall
  have hp := T.gain T.root
  exact ⟨k, sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))⟩

omit T in
/-- At a zero coordinate both endpoint phases have denominator dividing
the gcd of their gains. -/
lemma zero_gcd (h : GridDual L R p θ α) (hd : α d = 0) :
    Whole (θ (L d) * Nat.gcd (p (L d)) (p (R d))) := by
  have hw : Whole (α d - (θ (L d) + θ (R d))) := h.2 d
  apply Whole.gcd (h.1 _)
  have hz : Whole 0 := ⟨0, by simp⟩
  convert (hz.sub (show Whole _ from h.1 (R d))).sub (hw.mul (Whole.ofNat (p (R d)))) using 1
  rw [hd]
  ring

/-- If the parent phase has a small denominator, the coordinate to
its child has an integer multiple of absolute value less than one. -/
lemma edge_zero (h : GridDual L R p θ α) (hs : GridShort κ (A / B^2) α)
    {q : ℕ} (hq : (q : ℝ) < B) (hq0 : 0 < q) (i : F)
    (hl : Whole (θ (L i) * q)) : α i = 0 := by
  have hw : Whole (α i - (θ (L i) + θ (R i))) := h.2 i
  have he : Whole (α i * q * p (R i)) := by
    convert (((hw.mul (Whole.ofNat q)).mul (Whole.ofNat (p (R i)))).add
      (hl.mul (Whole.ofNat (p (R i))))).add (Whole.mul (h.1 (R i)) (Whole.ofNat q)) using 1
    ring
  have hb : 0 < B := by linarith [T.big]
  have ha := T.pos
  have hp := T.gain (R i)
  have hsmall : |α i * q * p (R i)| < 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ _),
      abs_of_nonneg (Nat.cast_nonneg (p (R i)) : (0 : ℝ) ≤ _)]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ A * B)
    calc
      _ = A * p (R i) * |α i| * B * q := by ring
      _ ≤ B * κ i * |α i| * B * q := by have := T.cap i; gcongr
      _ = κ i * |α i| * B^2 * q := by ring
      _ ≤ A * q := mul_le_mul_of_nonneg_right
        ((le_div_iff₀ (by positivity)).mp (hs i)) (by positivity)
      _ < A * B * 1 := by rw [mul_one]; exact mul_lt_mul_of_pos_left hq ha
  have hz := he.small hsmall
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))).resolve_right
    (by positivity)

/-- Propagation from the distinguished edge, including the suffix case. -/
lemma propagate (h : GridDual L R p θ α) (hs : GridShort κ (A / B^2) α)
    (hd : α d = 0) : ∀ i, α i = 0 := by
  let q := Nat.gcd (p (L d)) (p (R d))
  have hq : (q : ℝ) < B := T.gcd
  have hq0 : 0 < q := Nat.gcd_pos_of_pos_left _ (T.gain _)
  have start := T.root_whole h hs hq (zero_gcd h hd)
  have all := T.forward (fun u => Whole (θ u * q)) start (by
    intro i hp
    have he := T.edge_zero h hs hq hq0 i hp
    have hw : Whole (α i - (θ (L i) + θ (R i))) := h.2 i
    have hz : Whole 0 := ⟨0, by simp⟩
    convert (hz.sub hp).sub (hw.mul (Whole.ofNat q)) using 1
    rw [he]
    ring)
  exact fun i => T.edge_zero h hs hq hq0 i (all (L i))

lemma numerator_bound {C : ℝ} (hs : GridShort κ C α) {m : ℤ}
    (hm : α d * p (L d) * p (R d) = (m : ℝ)) : |(m : ℝ)| ≤ B * C := by
  have hb : 0 < B := by linarith [T.big]
  rw [← hm, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (p (L d)) : (0 : ℝ) ≤ _),
    abs_of_nonneg (Nat.cast_nonneg (p (R d)) : (0 : ℝ) ≤ _), mul_assoc]
  calc
    _ ≤ |α d| * (B * κ d) := mul_le_mul_of_nonneg_left T.loss (abs_nonneg _)
    _ = B * (κ d * |α d|) := by ring
    _ ≤ B * C := mul_le_mul_of_nonneg_left (hs d) hb.le

/-- Integer cancellation of two distinguished coordinates. Only the first
vector needs to satisfy the coarser bound. -/
lemma one_line (h : GridDual L R p θ α) (hs : GridShort κ (B^6) α)
    (k : GridDual L R p ψ β) (ks : GridShort κ (A / B^22) β)
    {m a : ℤ} (hm : α d * p (L d) * p (R d) = (m : ℝ))
    (ha : β d * p (L d) * p (R d) = (a : ℝ)) :
    ∀ i, (m : ℝ) * β i = (a : ℝ) * α i := by
  have hb : 1 ≤ B := by linarith [T.big]
  have hb0 : 0 < B := by linarith
  have hA := T.pos
  have hbound : 2 * B^9 ≤ B^22 := by
    calc
      _ ≤ B * B^9 := by gcongr; linarith [T.big]
      _ = B^10 := by ring
      _ ≤ B^22 := pow_le_pow_right₀ hb (by decide)
  have short : GridShort κ (A / B^2) (fun i => m * β i - a * α i) := by
    intro i
    have hκ := T.cap_pos i
    calc
      _ ≤ κ i * (|(m : ℝ) * β i| + |(a : ℝ) * α i|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hκ.le
      _ = |(m : ℝ)| * (κ i * |β i|) + |(a : ℝ)| * (κ i * |α i|) := by
        rw [abs_mul, abs_mul]; ring
      _ ≤ B * B^6 * (A / B^22) + B * (A / B^22) * B^6 := by
        have bm := T.numerator_bound hs hm
        have ba := T.numerator_bound ks ha
        have hi := hs i
        have ki := ks i
        gcongr
      _ = A * (2 * B^9) / B^22 / B^2 := by field_simp; ring
      _ ≤ A / B^2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hbound hA.le)
  have hz : (m : ℝ) * β d - a * α d = 0 := by rw [← hm, ← ha]; ring
  exact fun i => sub_eq_zero.mp (T.propagate (k.sub_mul h m a) short hz i)

end TreeSpan

/-- A direction for all vectors relevant to fine rounding. Minimality is
needed only among vectors satisfying the coarser bound. -/
structure GridGenerator (L R : F → U) (p : U → ℕ) (κ : F → ℝ) (B A : ℝ)
    (d : F) (θ : U → ℝ) (α : F → ℝ) (m : ℕ) : Prop where
  dual : GridDual L R p θ α
  short : GridShort κ (B^6) α
  pos : 0 < m
  coord : α d * p (L d) * p (R d) = (m : ℝ)
  multiples : ∀ ψ β, GridDual L R p ψ β → GridShort κ (A / B^22) β →
    ∃ k : ℤ, ∀ i, β i = k * α i

namespace TreeSpan
variable (T : TreeSpan L R p κ B A d)
include T

/-- Division with remainder on the distinguished numerator converts the
one-line statement over the reals into integer generation. -/
lemma generator (bigA : B^8 ≤ A)
    (h : GridDual L R p θ α) (hs : GridShort κ (B^6) α) (nz : ∃ i, α i ≠ 0) :
    ∃ θ α m, GridGenerator L R p κ B A d θ α m := by
  classical
  have hb : 0 < B := by linarith [T.big]
  have ne : α d ≠ 0 := by
    intro hz
    have hs' : GridShort κ (A / B^2) α := by
      intro i
      apply (hs i).trans
      rw [le_div_iff₀ (by positivity)]
      simpa only [← pow_add] using (show B^(6+2) ≤ A from bigA)
    obtain ⟨i, hi⟩ := nz
    exact hi (T.propagate h hs' hz i)
  let Good (m : ℕ) := 0 < m ∧ ∃ (ψ : U → ℝ) (β : F → ℝ),
    GridDual L R p ψ β ∧ GridShort κ (B^6) β ∧ β d * p (L d) * p (R d) = (m : ℝ)
  have ex : ∃ m, Good m := by
    obtain ⟨a, ha⟩ := h.whole d
    have al := T.gain (L d)
    have ar := T.gain (R d)
    have na : a ≠ 0 := by
      intro he
      rw [he, Int.cast_zero] at ha
      exact mul_ne_zero (mul_ne_zero ne (by positivity)) (by positivity) ha
    rcases lt_or_gt_of_ne na with hn | hp
    · refine ⟨(-a).toNat, by omega, _, _, h.sub_mul h 0 1, ?_, ?_⟩
      · intro i
        simpa using hs i
      · have he : (((-a).toNat : ℕ) : ℝ) = -(a : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -a by omega)
        simp [he, ha]
    · refine ⟨a.toNat, by omega, θ, α, h, hs, ?_⟩
      rw [ha]
      exact_mod_cast (Int.toNat_of_nonneg hp.le).symm
  let m := Nat.find ex
  obtain ⟨hm, ψ, β, k, ks, hm'⟩ : Good m := Nat.find_spec ex
  refine ⟨ψ, β, m, k, ks, hm, hm', ?_⟩
  intro χ γ l ls
  obtain ⟨a, ha⟩ := l.whole d
  have mpos : 0 < (m : ℤ) := by exact_mod_cast hm
  have line := T.one_line k ks l ls (m := (m : ℤ)) (by simpa using hm') ha
  let t := a / (m : ℤ)
  let r := a % (m : ℤ)
  have rl : 0 ≤ r := Int.emod_nonneg _ mpos.ne'
  have ru : r < (m : ℤ) := Int.emod_lt_of_pos _ mpos
  have eq : (t : ℝ) * (m : ℝ) + (r : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.ediv_mul_add_emod a (m : ℤ)
  have line' (i) : (m : ℝ) * ((1 : ℤ) * γ i - t * β i) = (r : ℝ) * β i := by
    have hi := line i
    push_cast at hi ⊢
    rw [← eq] at hi
    linarith only [hi]
  have rz : r = 0 := by
    by_contra nr
    have gr : Good r.toNat := by
      refine ⟨by omega, _, _, l.sub_mul k 1 t, ?_, ?_⟩
      · intro i
        apply le_trans _ (ks i)
        apply mul_le_mul_of_nonneg_left _ (T.cap_pos _).le
        apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) by positivity)
        have hi := congrArg abs (line' i)
        rw [abs_mul, abs_mul, abs_of_pos (show 0 < (m : ℝ) by positivity),
          abs_of_nonneg (Int.cast_nonneg rl)] at hi
        rw [hi]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ru.le) (abs_nonneg _)
      · have er : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg rl
        rw [er, Int.cast_one, one_mul, sub_mul, sub_mul, mul_assoc (t : ℝ) (β d),
          mul_assoc (t : ℝ), hm', ha]
        linarith
    have : m ≤ r.toNat := Nat.find_min' ex gr
    omega
  refine ⟨t, fun i => ?_⟩
  have hi := line' i
  simp only [rz, Int.cast_zero, Int.cast_one, one_mul, zero_mul] at hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (by positivity))

end TreeSpan

section Normalization
variable [Fintype U] [Fintype F]

/-- For zero correction, a successful rounding for any of these targets
would give a positive homogeneous solution inside the forbidden box. -/
def GridExclusion (L R : F → U) (p : U → ℕ) (κ : F → ℝ) (Λ ε : ℝ) : Prop :=
  ∀ t : F → ℝ, (∀ i, ε < t i ∧ t i ≤ 1/8) →
    ¬ GridCompatible L R p κ Λ (fun i => κ i * t i) (fun _ => 0)

theorem gridExclusion_of_rounding [DecidableEq U] {Λ ε : ℝ}
    (hε : ε ≤ 1/8) (hk : ∀ i, 0 < κ i)
    (none : ∀ z : F → ℤ, (∀ u, (p u : ℤ) ∣ gridIncident L R z u) →
        ¬ ∀ i, 0 < (z i : ℝ) ∧ (z i : ℝ) ≤ κ i / 4)
    (rounding : ∀ ω, GridCompatible L R p κ Λ ω (fun _ => 0) →
      ∃ z : F → ℤ, (∀ u, (p u : ℤ) ∣ gridIncident L R z u - 0) ∧
        ∀ i, |(z i : ℝ) - ω i| ≤ ε * κ i) :
    GridExclusion L R p κ Λ ε := by
  intro t ht comp
  obtain ⟨z, hz, hz'⟩ := rounding _ comp
  apply none z (by simpa using hz)
  intro i
  obtain ⟨lower, upper⟩ := abs_le.mp (hz' i)
  have hp := mul_lt_mul_of_pos_right (ht i).1 (hk i)
  have hu := mul_le_mul_of_nonneg_right (ht i).2 (hk i).le
  have he := mul_le_mul_of_nonneg_right hε (hk i).le
  constructor <;> linarith

lemma TreeSpan.exists_generator (T : TreeSpan L R p κ B A d) (bigA : B^8 ≤ A)
    (coarse : GridExclusion L R p κ (B^6) (1/32)) :
    ∃ θ α m, GridGenerator L R p κ B A d θ α m := by
  by_contra hn
  apply coarse (fun _ => 1/8) (fun _ => by norm_num)
  intro θ α h hs
  have hz (i) : α i = 0 := by
    by_contra nz
    exact hn (T.generator bigA h hs ⟨i, nz⟩)
  exact ⟨0, by simp [hz]⟩

/-- An integer-valued scalar product with the generator solves every
short test for the zero correction. -/
lemma GridGenerator.compatible_zero {m : ℕ} (G : GridGenerator L R p κ B A d θ α m)
    {ω : F → ℝ} (ht : Whole (∑ i, α i * ω i)) :
    GridCompatible L R p κ (A/B^22) ω (fun _ => 0) := by
  intro ψ β h hs
  obtain ⟨k, hk⟩ := G.multiples ψ β h hs
  simp only [hk, Int.cast_zero, mul_zero, sum_const_zero, sub_zero, mul_assoc, ← mul_sum]
  exact (Whole.ofInt k).mul ht

/-- The normalized coordinates are constrained by the absence of a
zero-correction target. -/
def NoIntegerTarget (w : F → ℝ) (ε : ℝ) : Prop :=
  ∀ t : F → ℝ, (∀ i, ε < t i ∧ t i ≤ 1/8) → ¬ Whole (∑ i, w i * t i)

lemma GridGenerator.no_target {m : ℕ} (G : GridGenerator L R p κ B A d θ α m)
    {ε : ℝ} (fine : GridExclusion L R p κ (A/B^22) ε) :
    NoIntegerTarget (fun i => κ i * α i) ε := by
  intro t ht hs
  apply fine t ht
  apply G.compatible_zero
  convert hs using 1
  exact sum_congr rfl (fun i _ => by ring)

/-- Starting from the lower endpoint of the interval of scalar products,
move every coordinate the same distance towards its opposite endpoint.
If the interval had length at least one, this would reach an integer. -/
lemma NoIntegerTarget.norm_lt {w : F → ℝ} {ε : ℝ} (h : NoIntegerTarget w ε)
    (he : ε < 1/16) : ∑ i, |w i| < 16 := by
  by_contra! hlarge
  let b (i : F) : ℝ := if 0 ≤ w i then 1/16 else 1/8
  let base := ∑ i, w i * b i
  let nrm := ∑ i, |w i|
  have hp : 0 < nrm := by unfold nrm; linarith
  let r := ((⌈base⌉ : ℝ) - base) / nrm
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (Int.le_ceil _)) hp.le
  have hr' : r ≤ 1/16 := (div_le_iff₀ hp).mpr (by unfold nrm; linarith [Int.ceil_lt_add_one base])
  let t (i : F) := if 0 ≤ w i then 1/16 + r else 1/8 - r
  apply h t (fun i => by unfold t; split <;> constructor <;> linarith)
  refine ⟨⌈base⌉, ?_⟩
  calc
    _ = ∑ i, (w i * b i + r * |w i|) := by
      refine sum_congr rfl fun i _ => ?_
      unfold t b
      split
      · rename_i hi
        rw [abs_of_nonneg hi]
        ring
      · rename_i hi
        rw [abs_of_neg (lt_of_not_ge hi)]
        ring
    _ = base + r * nrm := by rw [sum_add_distrib, ← mul_sum]
    _ = _ := by unfold r; rw [div_mul_cancel₀ _ hp.ne']; ring

/-- If both signs carried enough total weight, choosing the ratio on each
sign proportional to the opposite total would give zero exactly. -/
lemma NoIntegerTarget.negative_lt {w : F → ℝ} {ε : ℝ} (h : NoIntegerTarget w ε)
    (hb : 64 ≤ B) (he : ε < 1/(256*B)) (hd : 1/B ≤ w d) :
    ∑ i, max (-w i) 0 < 1/(2*B) := by
  have hb' : 0 < B := by linarith
  have hnorm := h.norm_lt (he.trans_le (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith))
  let P := ∑ i, max (w i) 0
  let N := ∑ i, max (-w i) 0
  have pu : P < 16 := lt_of_le_of_lt (sum_le_sum (fun i _ =>
    max_le (le_abs_self _) (abs_nonneg _))) hnorm
  have nu : N < 16 := lt_of_le_of_lt (sum_le_sum (fun i _ =>
    max_le (neg_le_abs _) (abs_nonneg _))) hnorm
  have pl : 1/(2*B) ≤ P := by
    apply le_trans _ (single_le_sum (f := fun i => max (w i) 0)
      (fun i _ => le_max_right _ _) (mem_univ d))
    apply le_trans _ (le_max_left _ _)
    exact (show 1/(2*B) ≤ 1/B by gcongr; linarith).trans hd
  by_contra! nl
  change 1/(2*B) ≤ N at nl
  have he' : ε * 128 < 1/(2*B) := by
    have : 1/(256*B) * 128 = 1/(2*B) := by field_simp; ring
    linarith
  let t (i : F) := if 0 ≤ w i then N/128 else P/128
  apply h t (fun i => by unfold t; split <;> constructor <;> linarith)
  refine ⟨0, ?_⟩
  calc
    _ = ∑ i, (max (w i) 0 * (N/128) - max (-w i) 0 * (P/128)) := by
      refine sum_congr rfl fun i _ => ?_
      unfold t
      split
      · rename_i hi
        rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
        ring
      · rename_i hi
        rw [max_eq_right (le_of_not_ge hi), max_eq_left (neg_nonneg.mpr (le_of_not_ge hi))]
        ring
    _ = P * (N/128) - N * (P/128) := by rw [sum_sub_distrib, ← sum_mul, ← sum_mul]
    _ = _ := by push_cast; ring

end Normalization

section Compatibility

/-- The ambiguity in a representation is one common alternating phase. -/
theorem TreeSpan.common_phase [Fintype U] (T : TreeSpan L R p κ B A d)
    (σ : U → ℤ) (sg : ∀ u, σ u = 1 ∨ σ u = -1) (opp : ∀ i, σ (R i) = -σ (L i))
    (h : GridDual L R p θ α) (hz : ∀ i, α i = 0) :
    ∃ y : ℝ, Whole (y * (univ.gcd p : ℕ)) ∧ ∀ u, Whole (θ u - σ u * y) := by
  classical
  let y := (σ T.root : ℝ) * θ T.root
  have hr : Whole (θ T.root - σ T.root * y) := by
    rcases sg T.root with e | e <;> exact ⟨0, by simp [y, e]⟩
  have same := T.forward (fun u => Whole (θ u - σ u * y)) hr (by
    intro i hi
    have he : Whole (α i - (θ (L i) + θ (R i))) := h.2 i
    have z : Whole 0 := ⟨0, by simp⟩
    convert (z.sub he).sub hi using 1
    rw [hz, opp, Int.cast_neg]
    ring)
  have localGcd (u : U) : Whole (y * p u) := by
    have hw : Whole (θ u * p u) := h.1 u
    convert (Whole.ofInt (σ u)).mul (hw.sub ((same u).mul (Whole.ofNat (p u)))) using 1
    rcases sg u with e | e <;> rw [e] <;> push_cast <;> ring
  have gcdAll (s : Finset U) : Whole (y * (s.gcd p : ℕ)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert u s _ ih =>
      rw [Finset.gcd_insert]
      exact Whole.gcd (localGcd u) ih
  exact ⟨y, gcdAll univ, same⟩

lemma Whole.sum {f : U → ℝ} (s : Finset U) (hf : ∀ u, Whole (f u)) :
    Whole (∑ u ∈ s, f u) := by
  choose k hk using hf
  exact ⟨∑ u ∈ s, k u, by simp [hk]⟩

theorem TreeSpan.zero_correction_phase [Fintype U] (T : TreeSpan L R p κ B A d)
    {σ e : U → ℤ} (sg : ∀ u, σ u = 1 ∨ σ u = -1) (opp : ∀ i, σ (R i) = -σ (L i))
    (h : GridDual L R p θ α) (hz : ∀ i, α i = 0)
    (div : ((univ.gcd p : ℕ) : ℤ) ∣ ∑ u, σ u * e u) : Whole (∑ u, θ u * e u) := by
  obtain ⟨y, hy, same⟩ := T.common_phase σ sg opp h hz
  obtain ⟨k, hk⟩ := div
  have diff : Whole (∑ u, (θ u - σ u * y) * e u) :=
    Whole.sum _ fun u => (same u).mul (Whole.ofInt (e u))
  convert diff.add (hy.mul (Whole.ofInt k)) using 1
  have he : ((univ.gcd p : ℕ) : ℝ) * k = ∑ u, (σ u : ℝ) * e u := by exact_mod_cast hk.symm
  rw [mul_assoc, he, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

end Compatibility

/-- Both normalization inequalities of (13). -/
structure GridNormalized [Fintype F] (κ α : F → ℝ) (B : ℝ) : Prop where
  norm : ∑ i, |κ i * α i| < 16
  negative : ∑ i, max (-(κ i * α i)) 0 < 1/(2*B)

/-- Tree data used by both calls to the rounding lemma. -/
structure GridTreeData [Fintype U] [Fintype F] (L R : F → U) (p : U → ℕ)
    (κ : F → ℝ) (B A : ℝ) (d : F) (σ : U → ℤ) extends TreeSpan L R p κ B A d where
  sg : ∀ u, σ u = 1 ∨ σ u = -1
  opp : ∀ i, σ (R i) = -σ (L i)
  ha : B^100 ≤ A
  hcap : ∀ i, A^2 ≤ B * κ i
  hf : (Fintype.card F : ℝ) ≤ B
  hu : Fintype.card U ≤ Fintype.card F + 1
  hmax : ∀ u, p u ≤ 2 ^ ⌈B⌉₊

/-- The generator together with its quantitative bounds. -/
structure GridDirection [Fintype F] (L R : F → U) (p : U → ℕ)
    (κ : F → ℝ) (B A : ℝ) (d : F) (θ : U → ℝ) (α : F → ℝ) (m : ℕ) : Prop
    extends GridGenerator L R p κ B A d θ α m, GridNormalized κ α B where
  small : (m : ℝ) < 16 * B
  low : 1/B ≤ κ d * α d

variable {U' F' : Type*} {L' R' : F' → U'} {p' : U' → ℕ} {κ' : F' → ℝ}
  {σ : U → ℤ} {σ' : U' → ℤ} {d' : F'} {m : ℕ}

/-- An inclusion of a suffix preserving the distinguished edge. -/
structure GridSuffix (L R : F → U) (p : U → ℕ) (κ : F → ℝ) (d : F) (σ : U → ℤ)
    (L' R' : F' → U') (p' : U' → ℕ) (κ' : F' → ℝ) (d' : F') (σ' : U' → ℤ) where
  vertex : U' ↪ U
  edge : F' ↪ F
  left : ∀ i, vertex (L' i) = L (edge i)
  right : ∀ i, vertex (R' i) = R (edge i)
  gain : ∀ u, p' u = p (vertex u)
  sign : ∀ u, σ' u = σ (vertex u)
  cap : ∀ i, κ' i = κ (edge i)
  dist : edge d' = d

section Bounds
variable [Fintype F]

lemma GridNormalized.mass {C : ℝ} (H : GridNormalized κ α B) (hC : 0 < C)
    (hCB : C ≤ B) {s : Finset F} {j : F} (hj : j ∈ s) (hj' : 1/C ≤ κ j * α j) :
    1/(2*C) ≤ ∑ i ∈ s, κ i * α i ∧ ∑ i ∈ s, κ i * α i < 16 := by
  have hn : ∑ i ∈ s, max (-(κ i * α i)) 0 < 1/(2*B) :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => le_max_right _ _)) H.negative
  have hs : 1/C ≤ ∑ i ∈ s, (κ i * α i + max (-(κ i * α i)) 0) := by
    apply le_trans _ (single_le_sum (f := fun i => κ i * α i + max (-(κ i * α i)) 0)
      (fun i _ => by linarith [le_max_left (-(κ i * α i)) 0]) hj)
    exact hj'.trans (le_add_of_nonneg_right (le_max_right _ _))
  rw [sum_add_distrib] at hs
  constructor
  · have h : 1/(2*B) ≤ 1/(2*C) := by gcongr
    have : 1/C = 1/(2*C) + 1/(2*C) := by field_simp; ring
    linarith
  · exact lt_of_le_of_lt ((sum_le_sum (fun i _ => le_abs_self _)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => abs_nonneg _))) H.norm

lemma GridNormalized.variation {D : ℝ} (H : GridNormalized κ α B) (hd : 0 < D)
    {s : Finset F} (hκ : ∀ i ∈ s, D ≤ κ i) :
    ∑ i ∈ s, |α i| < 16/D := by
  rw [lt_div_iff₀ hd, sum_mul]
  apply lt_of_le_of_lt _ H.norm
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => abs_nonneg _))
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hκ i hi).trans (le_abs_self _)) (abs_nonneg _)

variable [Fintype U]

lemma GridTreeData.direction (T : GridTreeData L R p κ B A d σ)
    (coarse : GridExclusion L R p κ (B^6) (1/32))
    (fine : GridExclusion L R p κ (A/B^22) (B^28/A)) :
    ∃ θ α m, GridDirection L R p κ B A d θ α m := by
  have hb : 1 ≤ B := by linarith [T.big]
  have hb' : 0 < B := by linarith
  have ha := T.pos
  have small : B^28/A < 1/(256*B) := by
    rw [div_lt_div_iff₀ ha (by positivity), one_mul]
    calc
      _ = B^29 * 256 := by ring
      _ < B^29 * B^2 := mul_lt_mul_of_pos_left (by nlinarith [T.big]) (by positivity)
      _ = B^31 := by ring
      _ ≤ A := (pow_le_pow_right₀ hb (by decide : 31 ≤ 100)).trans T.ha
  have coarseA := (pow_le_pow_right₀ hb (by decide : 8 ≤ 100)).trans T.ha
  obtain ⟨θ, α, m, G⟩ := T.toTreeSpan.exists_generator coarseA coarse
  have no := G.no_target fine
  have norm := no.norm_lt (small.trans_le
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith))
  have pos := G.pos
  have hml : 1 ≤ (m : ℝ) := by exact_mod_cast pos
  have hp : 0 < α d := by
    have hL := T.gain (L d)
    have hR := T.gain (R d)
    have hpos : 0 < α d * p (L d) * p (R d) := by rw [G.coord]; positivity
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hpos (by positivity)) (by positivity)
  have hm : (m : ℝ) ≤ B * (κ d * α d) := by
    rw [← G.coord, mul_assoc]
    exact (mul_le_mul_of_nonneg_left T.loss hp.le).trans_eq (by ring)
  have hd : 1/B ≤ κ d * α d := (div_le_iff₀ hb').mpr
    (by rw [mul_comm]; exact hml.trans hm)
  have absd : κ d * α d < 16 :=
    lt_of_le_of_lt ((le_abs_self _).trans (single_le_sum
      (f := fun i => |κ i * α i|) (fun i _ => abs_nonneg _) (mem_univ d))) norm
  refine ⟨θ, α, m, G, ⟨norm, no.negative_lt T.big small hd⟩, ?_, hd⟩
  rw [mul_comm]
  exact hm.trans_lt (mul_lt_mul_of_pos_left absd hb')

end Bounds

section Targets
variable [Fintype U] [Fintype F] {η : ℝ} {e e' : U → ℤ}

omit [Fintype F] in
lemma TreeSpan.gcd_bound (T : TreeSpan L R p κ B A d) :
    0 < univ.gcd p ∧ ((univ.gcd p : ℕ) : ℝ) < B := by
  have hd : univ.gcd p ∣ Nat.gcd (p (L d)) (p (R d)) :=
    Nat.dvd_gcd (Finset.gcd_dvd (mem_univ _)) (Finset.gcd_dvd (mem_univ _))
  have hg := Nat.gcd_pos_of_pos_left (p (R d)) (T.gain (L d))
  exact ⟨Nat.pos_of_dvd_of_pos hd hg,
    lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd hg hd) T.gcd⟩

/-- A single scalar congruence suffices for exact rounding compatibility.
The factor r is one on the tree, and m on the suffix. -/
theorem TreeSpan.compatible_factor (T : TreeSpan L R p κ B A d)
    (sg : ∀ u, σ u = 1 ∨ σ u = -1) (opp : ∀ i, σ (R i) = -σ (L i))
    {r : ℕ} (rp : 0 < r) (h : GridDual L R p θ α)
    (line : ∀ ψ β, GridDual L R p ψ β → GridShort κ (A/B^22) β →
      ∃ k : ℤ, ∀ i, (r : ℝ) * β i = k * α i)
    (scaled : ∀ u, e u = r * e' u)
    (div : ((univ.gcd p : ℕ) : ℤ) ∣ ∑ u, σ u * e' u)
    (target : Whole (η / r - ∑ u, θ u * e' u))
    (nonzero : ∑ i, κ i * α i ≠ 0) :
    GridCompatible L R p κ (A/B^22) (fun i => η / (∑ j, κ j * α j) * κ i) e := by
  intro ψ β k ks
  obtain ⟨a, ha⟩ := line ψ β k ks
  have zero := T.zero_correction_phase sg opp (k.sub_mul h (r : ℤ) a)
    (fun i => by rw [Int.cast_natCast, ha, sub_self]) div
  have dot : ∑ i, β i * (η / (∑ j, κ j * α j) * κ i) = a * (η / r) := by
    let M := ∑ i, κ i * α i
    have step : ∑ i, β i * (η / M * κ i) =
        (a * (η / r) / M) * (∑ i, κ i * α i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show β i = a * α i / (r : ℝ) from (eq_div_iff (by positivity)).mpr
        (by rw [mul_comm]; exact ha i)]
      ring
    exact step.trans (div_mul_cancel₀ _ nonzero)
  rw [dot]
  change Whole _
  convert ((Whole.ofInt a).mul target).sub zero using 1
  simp only [Int.cast_natCast, mul_sub, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  have he : (∑ u, ψ u * (e u : ℝ)) = (r : ℝ) * ∑ u, ψ u * e' u := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [scaled, Int.cast_mul, Int.cast_natCast]
    ring
  rw [he]
  ring

theorem GridDirection.compatible (T : GridTreeData L R p κ B A d σ)
    (G : GridDirection L R p κ B A d θ α m)
    (div : ((univ.gcd p : ℕ) : ℤ) ∣ ∑ u, σ u * e u)
    (target : Whole (η - ∑ u, θ u * e u)) :
    GridCompatible L R p κ (A/B^22) (fun i => η / (∑ j, κ j * α j) * κ i) e := by
  have hb : 0 < B := by linarith [T.big]
  have mass := G.toGridNormalized.mass hb le_rfl (mem_univ d) G.low
  refine T.toTreeSpan.compatible_factor T.sg T.opp (r := 1) (by decide) G.dual
    ?_ (fun _ => by simp) div (by simpa using target) ?_
  · simpa using G.multiples
  · exact (lt_of_lt_of_le (by positivity) mass.1).ne'

end Targets

section Suffix
variable [Fintype F] [Fintype F'] [Fintype U'] {Q η : ℝ}
  (S : GridSuffix L R p κ d σ L' R' p' κ' d' σ')
  (T : GridTreeData L' R' p' κ' B Q d' σ')
  (G : GridDirection L R p κ B A d θ α m)
include S T G

theorem GridSuffix.mass :
    1/(2*B) ≤ ∑ i, κ' i * α (S.edge i) ∧ ∑ i, κ' i * α (S.edge i) < 16 := by
  have hb : 0 < B := by linarith [T.big]
  have hm := G.toGridNormalized.mass hb le_rfl
    (show d ∈ univ.map S.edge from mem_map.mpr ⟨d', mem_univ _, S.dist⟩) G.low
  simpa only [sum_map, S.cap] using hm

theorem GridSuffix.compatible {e e' : U' → ℤ}
    (scaled : ∀ u, e u = m * e' u)
    (div : ((univ.gcd p' : ℕ) : ℤ) ∣ ∑ u, σ' u * e' u)
    (target : Whole (η / m - ∑ u, θ (S.vertex u) * e' u)) :
    GridCompatible L' R' p' κ' (Q/B^22) (fun i => η / (∑ j, κ' j * α (S.edge j)) * κ' i) e := by
  have h : GridDual L' R' p' (fun u => θ (S.vertex u)) (fun i => α (S.edge i)) := by
    constructor
    · intro u
      rw [S.gain]
      exact G.dual.1 _
    · intro i
      simp only [S.left, S.right]
      exact G.dual.2 _
  have hs : GridShort κ' (B^6) (fun i => α (S.edge i)) := by
    intro i
    rw [S.cap]
    exact G.short _
  refine T.toTreeSpan.compatible_factor T.sg T.opp G.pos h ?_ scaled div target ?_
  · intro ψ β k ks
    obtain ⟨a, ha⟩ := k.whole d'
    have hm : α (S.edge d') * p' (L' d') * p' (R' d') = ((m : ℤ) : ℝ) := by
      rw [S.gain, S.gain, S.left, S.right, S.dist, Int.cast_natCast]
      exact G.coord
    refine ⟨a, ?_⟩
    simpa using T.toTreeSpan.one_line h hs k ks hm ha
  · have hb : 0 < B := by linarith [T.big]
    exact (lt_of_lt_of_le (by positivity) (S.mass T G).1).ne'

end Suffix

/-- Connectivity restricted to a prescribed set of edges. This description
does not require a choice of a path or a particular traversal order. -/
def GridReach (L R : F → U) (s : Finset F) (v w : U) : Prop :=
  ∀ P : U → Prop, P v → (∀ i ∈ s, P (L i) ↔ P (R i)) → P w

/-- The distance between the phases at the ends of an edge is at most
the size of the dual coordinate. -/
theorem GridDual.edge_variation (h : GridDual L R p θ α)
    (sg : ∀ u, σ u = 1 ∨ σ u = -1) (opp : ∀ i, σ (R i) = -σ (L i)) (i : F) :
    ∃ z : ℤ, |(σ (L i) : ℝ) * θ (L i) - σ (R i) * θ (R i) - z| ≤ |α i| := by
  obtain ⟨k, hk⟩ := h.2 i
  refine ⟨-(σ (L i) * k), ?_⟩
  rw [opp, Int.cast_neg, Int.cast_neg, Int.cast_mul, ← hk]
  have hw : |(σ (L i) : ℝ)| = 1 := by rcases sg (L i) with e | e <;> simp [e]
  apply le_of_eq
  conv => rhs; rw [← one_mul |α i|, ← hw, ← abs_mul]
  congr 1
  ring

theorem TreeSpan.connected (T : TreeSpan L R p κ B A d) [Fintype F]
    (u v : U) : GridReach L R univ u v := by
  intro P hu step
  have all := T.forward (fun w => P T.root ↔ P w) Iff.rfl
    (fun i h => h.trans (step i (mem_univ i)))
  exact (all v).mp ((all u).mpr hu)

/-- Grow a connected set of edges. A repeated edge contributes no
additional cost because both its endpoints have already been bounded. -/
theorem GridReach.variation {u v : U} {s : Finset F} (path : GridReach L R s u v)
    {ξ : U → ℝ} {a : F → ℝ} (pos : ∀ i, 0 ≤ a i)
    (edge : ∀ i, ∃ z : ℤ, |ξ (L i) - ξ (R i) - z| ≤ a i) :
    ∃ z : ℤ, |ξ u - ξ v - z| ≤ ∑ i ∈ s, a i := by
  classical
  let D (t : Finset F) (w : U) := ∃ z : ℤ, |ξ u - ξ w - z| ≤ ∑ i ∈ t, a i
  let P (w : U) := ∃ t ⊆ s, D t w ∧ ∀ i ∈ t, D t (L i) ∧ D t (R i)
  have mono {t t' : Finset F} {w} (h : t ⊆ t') : D t w → D t' w := by
    rintro ⟨z, hz⟩
    exact ⟨z, hz.trans (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => pos i))⟩
  have step (i) (hi : i ∈ s) (x y : U)
      (ends : (x = L i ∧ y = R i) ∨ (x = R i ∧ y = L i))
      (dist : ∃ z : ℤ, |ξ x - ξ y - z| ≤ a i) : P x → P y := by
    rintro ⟨t, ht, hx, old⟩
    by_cases used : i ∈ t
    · refine ⟨t, ht, ?_, old⟩
      rcases ends with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (old i used).2
      · exact (old i used).1
    have hy : D (insert i t) y := by
      obtain ⟨z, hz⟩ := hx
      obtain ⟨k, hk⟩ := dist
      refine ⟨k+z, ?_⟩
      rw [sum_insert used, Int.cast_add,
        show ξ u - ξ y - (k + (z : ℝ)) = (ξ x - ξ y - k) + (ξ u - ξ x - z) by ring]
      exact (abs_add_le _ _).trans (add_le_add hk hz)
    refine ⟨insert i t, insert_subset hi ht, hy, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · have hx' := mono (subset_insert j t) hx
      rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx', hy⟩
      · exact ⟨hy, hx'⟩
    · exact ⟨mono (subset_insert _ _) (old j hj).1, mono (subset_insert _ _) (old j hj).2⟩
  have start : P u := ⟨∅, empty_subset _, ⟨0, by simp⟩, by simp⟩
  obtain ⟨t, ht, hv, _⟩ := path P start (by
    intro i hi
    refine ⟨step i hi _ _ (.inl ⟨rfl,rfl⟩) (edge i), step i hi _ _ (.inr ⟨rfl,rfl⟩) ?_⟩
    obtain ⟨z, hz⟩ := edge i
    refine ⟨-z, ?_⟩
    rw [Int.cast_neg, show ξ (R i) - ξ (L i) - -(z : ℝ) =
      -(ξ (L i) - ξ (R i) - z) by ring, abs_neg]
    exact hz)
  exact mono ht hv

namespace GridTreeData
variable [Fintype U] [Fintype F] (T : GridTreeData L R p κ B A d σ)
    (G : GridDirection L R p κ B A d θ α m)
include T G

theorem path_variation {s : Finset F} {u v : U} (path : GridReach L R s u v)
    (hκ : ∀ i ∈ s, B^3 * p T.root ≤ κ i) :
    ∃ z : ℤ, |(σ u : ℝ) * θ u - σ v * θ v - z| < 16/(B^3 * p T.root) := by
  have hb : 0 < B := by linarith [T.big]
  have hp := T.gain T.root
  obtain ⟨z, hz⟩ := path.variation (ξ := fun w => σ w * θ w)
    (fun i => abs_nonneg (α i)) (G.dual.edge_variation T.sg T.opp)
  exact ⟨z, hz.trans_lt (G.toGridNormalized.variation (by positivity) hκ)⟩

theorem variation (u v : U) :
    ∃ z : ℤ, |(σ u : ℝ) * θ u - σ v * θ v - z| < 16*B/A^2 := by
  have hb : 0 < B := by linarith [T.big]
  have ha := T.pos
  obtain ⟨z, hz⟩ := (T.toTreeSpan.connected u v).variation (ξ := fun w => σ w * θ w)
    (fun i => abs_nonneg (α i)) (G.dual.edge_variation T.sg T.opp)
  have cap (i : F) (_ : i ∈ univ) : A^2 / B ≤ κ i :=
    (div_le_iff₀ hb).mpr (by rw [mul_comm]; exact T.hcap i)
  rw [show 16*B/A^2 = 16/(A^2 / B) by rw [div_div_eq_mul_div]]
  exact ⟨z, hz.trans_lt (G.toGridNormalized.variation (by positivity) cap)⟩

end GridTreeData
end
end BDR.Sharp

