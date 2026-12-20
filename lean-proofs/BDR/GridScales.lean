import BDR.GridPackets
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Dyadic scales for reversible gains

Each reversal reserves two open gaps, so disjoint pairs of gaps can
be used independently. Match the first gaps of an interval with the
last gaps. Every gain so obtained spans the middle. Pigeonholing by
the ceiling of its binary logarithm gives the required multiplicity.
We take the largest available scale so that enlarging the interval
cannot decrease the scale.
-/

open Finset
namespace BDR.Sharp

/-- Repeated positive integer gains in a common dyadic interval. -/
theorem dyadic_repetitions {n m count : ℕ} (gain : Fin m → ℕ)
    (bounds : ∀ t, 0 < gain t ∧ gain t ≤ n)
    (enough : (Nat.clog 2 n + 1) * count ≤ m) :
    ∃ e ≤ Nat.clog 2 n, ∃ f : Fin count ↪ Fin m,
      ∀ j, 2^e < 2 * gain (f j) ∧ gain (f j) ≤ 2^e := by
  let bin (t : Fin m) : Fin (Nat.clog 2 n + 1) :=
    ⟨Nat.clog 2 (gain t), Nat.lt_succ_of_le (Nat.clog_mono_right _ (bounds t).2)⟩
  obtain ⟨e,he⟩ := Fintype.exists_le_card_fiber_of_mul_le_card bin
    (n := count) (by simpa only [Fintype.card_fin] using enough)
  let S := univ.filter (fun t => bin t = e)
  have size : count ≤ S.card := he
  let f : Fin count ↪ Fin m :=
    ((Fin.castLEOrderEmb size).trans (S.orderEmbOfFin rfl)).toEmbedding
  refine ⟨e.val, Nat.le_of_lt_succ e.isLt, f, fun j => ?_⟩
  have mem : f j ∈ S := S.orderEmbOfFin_mem rfl (Fin.castLE size j)
  have eq : Nat.clog 2 (gain (f j)) = e.val := congrArg Fin.val (mem_filter.mp mem).2
  refine ⟨?_, eq ▸ Nat.le_pow_clog (by decide : 1 < 2) (gain (f j))⟩
  rcases h : e.val with _ | k
  · have := (bounds (f j)).1
    simp only [pow_zero]
    omega
  · have hlt : 2^k < gain (f j) :=
      Nat.pow_lt_of_lt_clog (by rw [eq,h]; omega)
    rw [Nat.pow_succ]
    omega

namespace MarkedGrid
variable {n H q : ℕ}

theorem mark_mono (G : MarkedGrid n H q) {i a b : ℕ}
    (hi : i < H) (hab : a ≤ b) (hb : b < q) : G.mark i a ≤ G.mark i b := by
  rcases hab.eq_or_lt with e|lt
  · rw [e]
  · exact (G.strict _ _ _ hi lt hb).le

/-- The open gap with index j lies between columns j and j+1. -/
def InGap (G : MarkedGrid n H q) (i j v : ℕ) : Prop :=
  G.mark i j < G.pos i v ∧ G.pos i v < G.mark i (j+1)

/-- The two gap indices and both sign choices of a reversible gain. -/
structure Reversal (G : MarkedGrid n H q) (i : ℕ) where
  left : ℕ
  right : ℕ
  ordered : left < right
  x : ℕ
  y : ℕ
  neg : GridSelection
  up : x ∈ G.up i
  down : y ∈ G.down i
  first : G.InGap i left x
  last : G.InGap i right y
  negUp : neg.up ⊆ G.up i
  negDown : neg.down ⊆ G.down i
  gaps : ∀ v ∈ neg.up ∪ neg.down, G.InGap i left v ∨ G.InGap i right v
  opposite : neg.gain (G.pos i) = -(GridSelection.single x y).gain (G.pos i)
  antitone : Antitone (neg.profile (G.pos i))

variable {G : MarkedGrid n H q} {i a b l u m count P : ℕ}

def Reversal.gain (r : G.Reversal i) : ℕ := G.pos i r.y - G.pos i r.x

def Reversal.support (r : G.Reversal i) : Finset ℕ :=
  {r.x, r.y} ∪ (r.neg.up ∪ r.neg.down)

theorem Reversal.in_gap (r : G.Reversal i) (v : ℕ) (hv : v ∈ r.support) :
    G.InGap i r.left v ∨ G.InGap i r.right v := by
  rcases mem_union.mp hv with h|h
  · rcases mem_insert.mp h with e|e
    · exact Or.inl (e.symm ▸ r.first)
    · exact Or.inr ((mem_singleton.mp e).symm ▸ r.last)
  · exact r.gaps v h

theorem Reversal.positive (r : G.Reversal i) (hi : i < H) (hr : r.right < q) :
    0 < r.gain ∧ (GridSelection.single r.x r.y).gain (G.pos i) = r.gain ∧
      Monotone ((GridSelection.single r.x r.y).profile (G.pos i)) := by
  have lt := G.mark_mono hi (show r.left+1 ≤ r.right from r.ordered) hr
  have h₁ := r.first.2
  have h₂ := r.last.1
  unfold Reversal.gain
  rw [GridSelection.single_gain]
  exact ⟨by omega, by omega, GridSelection.single_profile_mono (by omega)⟩

theorem exists_reversal (G : MarkedGrid n H q) (hi : i < H) (hab : a < b) (hb : b+1 < q) :
    ∃ r : G.Reversal i, r.left = a ∧ r.right = b := by
  obtain ⟨x,y,neg,hx,hy,lx,ux,ly,uy,_,_,up,down,_,_,gaps,opp,anti⟩ :=
    (G.localBalance i a hi (by omega)).reversible (G.localBalance i b hi hb)
      (G.mark_mono hi hab (by omega))
  exact ⟨⟨a,b,hab,x,y,neg,hx,hy,⟨lx,ux⟩,⟨ly,uy⟩,up,down,gaps,opp,anti⟩, rfl, rfl⟩

/-- A family at scale P with all 2·count gaps distinct. -/
structure Repeated (G : MarkedGrid n H q) (i a b count P : ℕ)
    (r : Fin count → G.Reversal i) : Prop where
  inside : ∀ j, a ≤ (r j).left ∧ (r j).right < b
  distinct : ∀ j k, j ≠ k → (r j).left ≠ (r k).left ∧ (r j).right ≠ (r k).right
  across : ∀ j k, (r j).left ≠ (r k).right
  gains : ∀ j, P < 2 * (r j).gain ∧ (r j).gain ≤ P

theorem Repeated.mono {r : Fin count → G.Reversal i} (h : G.Repeated i l u count P r)
    (hl : a ≤ l) (hu : u ≤ b) : G.Repeated i a b count P r :=
  ⟨fun j => ⟨hl.trans (h.inside j).1, (h.inside j).2.trans_le hu⟩,
    h.distinct, h.across, h.gains⟩

theorem Repeated.disjoint {r : Fin count → G.Reversal i} (h : G.Repeated i a b count P r)
    (hi : i < H) (hb : b < q) {j k : Fin count} (hne : j ≠ k) :
    Disjoint (r j).support (r k).support := by
  refine disjoint_left.mpr fun v hv hv' => ?_
  have same {x y : ℕ} (hx : x < b) (hy : y < b)
      (px : G.InGap i x v) (py : G.InGap i y v) : x = y := by
    rcases lt_trichotomy x y with lt|eq|gt
    · have := G.mark_mono hi (show x+1 ≤ y from lt) (by omega)
      unfold InGap at *
      omega
    · exact eq
    · have := G.mark_mono hi (show y+1 ≤ x from gt) (by omega)
      unfold InGap at *
      omega
  have hj := (h.inside j).2
  have hk := (h.inside k).2
  have lj := (r j).ordered.trans hj
  have lk := (r k).ordered.trans hk
  rcases (r j).in_gap _ hv with l|l <;> rcases (r k).in_gap _ hv' with p|p
  · exact (h.distinct j k hne).1 (same lj lk l p)
  · exact h.across j k (same lj hk l p)
  · exact h.across k j (same lk hj p l)
  · exact (h.distinct j k hne).2 (same hj hk l p)

/-- All candidate powers of two. No exponent above ⌈log₂ n⌉ can
occur since every gain is at most n. -/
noncomputable def scales (G : MarkedGrid n H q) (i a b count : ℕ) : Finset ℕ := by
  classical
  exact ((range (Nat.clog 2 n + 1)).image (fun e => 2^e)).filter
    fun P => ∃ r, G.Repeated i a b count P r

theorem mem_scales : P ∈ G.scales i a b count ↔
    (∃ e ≤ Nat.clog 2 n, 2^e = P) ∧ ∃ r, G.Repeated i a b count P r := by
  classical
  simp only [scales, mem_filter, mem_image, mem_range, Nat.lt_succ_iff]

/-- P_i([a,b]) in the appendix. Zero represents the absence of a family. -/
noncomputable def reversibleScale (G : MarkedGrid n H q) (i a b count : ℕ) : ℕ :=
  (G.scales i a b count).sup id

theorem reversibleScale_mono (G : MarkedGrid n H q) (i count : ℕ)
    (hl : a ≤ l) (hu : u ≤ b) :
    G.reversibleScale i l u count ≤ G.reversibleScale i a b count := by
  refine sup_mono ?_
  intro P h
  obtain ⟨power,r,hr⟩ := mem_scales.mp h
  exact mem_scales.mpr ⟨power,r,hr.mono hl hu⟩

theorem reversibleScale_upper (G : MarkedGrid n H q)
    (hi : i < H) (hb : b < q) (hc : 0 < count) (a : ℕ) :
    G.reversibleScale i a b count ≤ 2 * (G.mark i b - G.mark i a) := by
  refine Finset.sup_le ?_
  intro P h
  obtain ⟨_,r,hr⟩ := mem_scales.mp h
  let j : Fin count := ⟨0,hc⟩
  obtain ⟨hl,hu⟩ := hr.inside j
  have le := (r j).ordered
  have x := (r j).first.1
  have y := (r j).last.2
  have lo := G.mark_mono hi hl (by omega)
  have up := G.mark_mono hi (show (r j).right+1 ≤ b from hu) hb
  have half := (hr.gains j).1
  unfold Reversal.gain at half
  change P ≤ _
  omega

/-- Match m leftmost gaps with m rightmost gaps. Every selected gain
exceeds the width of the specified middle interval [l,u]. -/
theorem exists_scale (G : MarkedGrid n H q) (hi : i < H) (hb : b < q)
    (left : a + m ≤ l) (mid : l ≤ u) (right : u + m ≤ b)
    (hc : 0 < count) (enough : (Nat.clog 2 n + 1) * count ≤ m) :
    ∃ P ∈ G.scales i a b count, G.mark i u - G.mark i l < P := by
  have existsPair (j : Fin m) :
      ∃ r : G.Reversal i, r.left = a + j.val ∧ r.right = b - m + j.val :=
    G.exists_reversal hi (by omega) (by omega)
  choose r hl hr using existsPair
  have span (j : Fin m) : G.mark i u - G.mark i l < (r j).gain ∧ (r j).gain ≤ n := by
    have lj := hl j
    have rj := hr j
    have low := G.mark_mono hi (show (r j).left+1 ≤ l by omega) (by omega)
    have high := G.mark_mono hi (show u ≤ (r j).right by omega) (by omega)
    have middle := G.mark_mono hi mid (by omega)
    have x := (r j).first.2
    have y := (r j).last.1
    have top := G.pos_le i (r j).y hi (mem_union_right _ (r j).down)
    unfold Reversal.gain
    omega
  obtain ⟨e,he,f,hf⟩ := dyadic_repetitions (fun j => (r j).gain)
    (fun j => ⟨lt_of_le_of_lt (Nat.zero_le _) (span j).1, (span j).2⟩) enough
  let j₀ : Fin count := ⟨0,hc⟩
  refine ⟨2^e, mem_scales.mpr ⟨⟨e,he,rfl⟩, r ∘ f, ?_⟩,
    (span (f j₀)).1.trans_le (hf j₀).2⟩
  refine ⟨?_, ?_, ?_, hf⟩
  · intro j
    simp only [Function.comp_apply, hl, hr]
    omega
  · intro j k hne
    have ne : (f j).val ≠ (f k).val := fun h => hne (f.injective (Fin.ext h))
    simp only [Function.comp_apply, hl, hr]
    omega
  · intro j k
    simp only [Function.comp_apply, hl, hr]
    omega

/-- Interior lower and exterior upper bounds, with an attaining
family at the largest dyadic scale. -/
theorem scale_bounds (G : MarkedGrid n H q) (hi : i < H) (hb : b < q)
    (left : a + m ≤ l) (mid : l ≤ u) (right : u + m ≤ b)
    (hc : 0 < count) (enough : (Nat.clog 2 n + 1) * count ≤ m) :
    G.mark i u - G.mark i l < G.reversibleScale i a b count ∧
    G.reversibleScale i a b count ≤ 2 * (G.mark i b - G.mark i a) ∧
    (∃ e ≤ Nat.clog 2 n, 2^e = G.reversibleScale i a b count) ∧
    ∃ r, G.Repeated i a b count (G.reversibleScale i a b count) r := by
  obtain ⟨P,hP,gt⟩ := G.exists_scale hi hb left mid right hc enough
  obtain ⟨p,hp,he⟩ := exists_mem_eq_sup _ ⟨P,hP⟩ id
  have attained : G.reversibleScale i a b count ∈ G.scales i a b count := by
    unfold reversibleScale
    rw [he]
    exact hp
  exact ⟨gt.trans_le (le_sup (f := id) hP), G.reversibleScale_upper hi hb hc a,
    mem_scales.mp attained⟩

/-- The number of pairs required in the definition of P_i. -/
def repetitionCount (T : ℕ) : ℕ := Nat.nthRoot 4 (2^T)

theorem repetitionCount_pos (T : ℕ) : 0 < repetitionCount T := by
  change 1 ≤ Nat.nthRoot 4 (2^T)
  rw [Nat.le_nthRoot_iff (by decide), one_pow]
  exact Nat.one_le_pow _ _ (by decide)

theorem bins_mul_eight {T : ℕ} (ht : 16 ≤ T) : 8 * (T^3 + 1) ≤ 2^T := by
  induction T, ht using Nat.le_induction with
  | base => decide
  | succ T ht ih =>
    have sq : 16*T ≤ T^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ ht
    have cb : 16*T^2 ≤ T^3 := by
      rw [show T^3 = T * T^2 by ring]
      exact Nat.mul_le_mul_right _ ht
    rw [show (T+1)^3 = T^3 + 3*T^2 + 3*T + 1 by ring, Nat.pow_succ 2 T]
    omega

theorem enough_gaps {T L : ℕ} (ht : 16 ≤ T) (hn : Nat.log 2 n + 1 ≤ T^3)
    (hL : (2^T)^2 ≤ L) :
    (Nat.clog 2 n + 1) * repetitionCount T ≤ L / 8 := by
  have lg : Nat.clog 2 n ≤ T^3 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_of_log_lt (by decide) hn).le
  have bins : 8 * (Nat.clog 2 n + 1) ≤ 2^T :=
    (Nat.mul_le_mul_left 8 (Nat.add_le_add_right lg 1)).trans (bins_mul_eight ht)
  have count : repetitionCount T ≤ 2^T :=
    (Nat.le_pow (by decide : 0 < 4)).trans (Nat.pow_nthRoot_le (Or.inl (by decide)))
  rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm _ 8, ← Nat.mul_assoc]
  exact (Nat.mul_le_mul bins count).trans (by rwa [← pow_two])

/-- For intervals of length at least B², the middle half extended by
ten columns at each end, and every smaller central interval, is covered
by the lower bound. -/
theorem interval_scale_bounds (G : MarkedGrid n H q) {T : ℕ}
    (ht : 16 ≤ T) (hn : Nat.log 2 n + 1 ≤ T^3) (hi : i < H) (hb : b < q)
    (len : (2^T)^2 ≤ b-a)
    (left : a + (b-a)/4 ≤ l+10) (mid : l ≤ u) (right : u + (b-a)/4 ≤ b+10) :
    let P := G.reversibleScale i a b (repetitionCount T)
    G.mark i u - G.mark i l < P ∧ P ≤ 2 * (G.mark i b - G.mark i a) ∧
    (∃ e ≤ Nat.clog 2 n, 2^e = P) ∧
    ∃ r, G.Repeated i a b (repetitionCount T) P r := by
  have long : 80 ≤ b-a := (Nat.le_trans (show 80 ≤ (2^16)^2 by decide)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) ht) 2)).trans len
  exact G.scale_bounds hi hb (by omega) mid (by omega)
    (repetitionCount_pos T) (enough_gaps ht hn len)

/-- Use the binary logarithm of P as an integer height. The paper's
base-B height is this number divided by T. -/
noncomputable def height (G : MarkedGrid n H q) (T i a b : ℕ) : ℕ :=
  Nat.log 2 (G.reversibleScale i a b (repetitionCount T))

theorem height_mono (G : MarkedGrid n H q) (T i : ℕ) (hl : a ≤ l) (hu : u ≤ b) :
    G.height T i l u ≤ G.height T i a b :=
  Nat.log_mono_right (G.reversibleScale_mono i _ hl hu)

theorem height_spec (G : MarkedGrid n H q) {T : ℕ}
    (ht : 16 ≤ T) (hn : Nat.log 2 n + 1 ≤ T^3) (hi : i < H) (hb : b < q)
    (len : (2^T)^2 ≤ b-a) :
    G.height T i a b ≤ T * gridDepth T n ∧
    2^(G.height T i a b) = G.reversibleScale i a b (repetitionCount T) ∧
    ∃ r, G.Repeated i a b (repetitionCount T) (2^(G.height T i a b)) r := by
  have mid : a + (b-a)/4 + (b-a)/4 ≤ b+10 := by
    have := Nat.pow_pos (n := 2) (Nat.pow_pos (n := T) (by decide : 0 < 2))
    omega
  obtain ⟨_,_,⟨e,he,eq⟩,r,hr⟩ := G.interval_scale_bounds ht hn hi hb len
    (Nat.le_add_right _ 10) le_rfl mid
  have depth : Nat.clog 2 n ≤ T * gridDepth T n := by
    have bound := Nat.le_pow_clog (Nat.one_lt_pow (Nat.ne_of_gt (by omega : 0 < T))
      (by decide : 1 < 2)) n
    rw [← Nat.pow_mul] at bound
    exact (Nat.clog_le_of_le_pow bound).trans
      (Nat.mul_le_mul_left T (Nat.le_add_left _ _))
  unfold height
  rw [← eq, Nat.log_pow (by decide)]
  exact ⟨he.trans depth, rfl, r, eq.symm ▸ hr⟩

end MarkedGrid
end BDR.Sharp
