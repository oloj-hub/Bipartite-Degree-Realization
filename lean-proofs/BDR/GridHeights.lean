import BDR.GridLevels
import BDR.GridIntervals
import BDR.GridSwaps

/-!
# Heights on one nested sequence of intervals

Array layer i is grid row i+1. The integer height is the binary
logarithm of the reversible scale, so dividing it by T gives the
height in base B. At a positive time the chosen child contains the
preceding intervals on both neighbors as well as on the same layer.
-/

namespace BDR.Sharp
open Finset MarkedGrid

variable {n H q T : ℕ} {G : MarkedGrid n H q}

noncomputable def layerScale (G : MarkedGrid n H q) (T i : ℕ) (I : ColInterval) :=
  G.reversibleScale (i+1) I.left I.right (repetitionCount T)

noncomputable def childScale (G : MarkedGrid n H q) (T : ℕ) (I : ColInterval)
    (i : ℕ) (j : Fin (2^200)) := layerScale G T i (I.child j.val)

def FewIsolated (G : MarkedGrid n H q) (T : ℕ) (I : ℕ → ColInterval)
    (pick : ℕ → Fin (2^200)) : Prop :=
  ∀ i k, i < T^5 → k ≤ T^3+1 → ((Icc 1 (12*T)).filter
    (fun s => Isolated (childScale G T (I s)) i (2^k) (pick s))).card ≤ T/4

def childBad (G : MarkedGrid n H q) (T : ℕ) (I : ℕ → ColInterval)
    (pick : ℕ → Fin (2^200)) (i s : ℕ) : Prop :=
  RankBad (childScale G T (I s)) (T^5) i (pick s)

/-- One chain per initial interval. Time indices are common to the
layers, while the level at a given time depends on the layer. -/
structure HeightArray (G : MarkedGrid n H q) (T : ℕ) where
  large : 16 ≤ T
  size : Nat.log 2 n + 1 ≤ T^3
  rows : T^5 + 2 ≤ H
  I : ℕ → ColInterval
  pick : ℕ → Fin (2^200)
  left : 10 ≤ (I (12*T)).left
  right : (I (12*T)).right + 10 < q
  gaps : ∀ s, s ≤ 12*T → (I s).gaps = levelGaps T s
  descent : ∀ s, 0 < s → s ≤ 12*T → I (s-1) = (I s).child (pick s).val
  level : ℕ → ℕ → ℕ
  time_ok : ∃ X : GoodLevels (T^5) (10*T) (T/4) (childBad G T I pick), X.level = level
  isolated : FewIsolated G T I pick

theorem exists_heightArray (G : MarkedGrid n H q) (ht : 16 ≤ T)
    (hn : Nat.log 2 n + 1 ≤ T^3) (hh : T^5+2 ≤ H) (hq : 2^(3000*T) ≤ q)
    {a b c : ℕ} (ha : a < 2^(10*T)) (hb : b < 2^(5*T)) (hc : c < 2^(8*T)) :
    ∃ A : HeightArray G T, A.I (12*T) = initialInterval T a b c := by
  obtain ⟨I,pick,root,desc,few,isol⟩ := choose_nested (show 1 ≤ T by omega)
    (initialInterval T a b c) (fun _ J j => J.child j.val) (layerScale G T)
  obtain ⟨times⟩ := skip_bad_levels
    (fun i s => RankBad (childScale G T (I s)) (T^5) i (pick s))
    (show 10*T+T/4 ≤ 12*T by omega) few
  have ends := initialInterval_bounds (by omega : 1 ≤ T) ha hb hc
  have gaps (s) (hs : s ≤ 12*T) : (I s).gaps = levelGaps T s := by
    induction hs using Nat.decreasingInduction with
    | self => rw [root, initialInterval_gaps]
    | of_succ s hs ih =>
      have step := desc (s+1) (by omega) hs
      rw [Nat.add_sub_cancel] at step
      rw [step]
      exact ColInterval.child_gaps ih _
  refine ⟨⟨ht,hn,hh,I,pick,?_,?_,gaps,desc,times.level,⟨times,rfl⟩,isol⟩,root⟩
  · rw [root]
    exact ends.1
  · rw [root]
    exact ends.2.trans_le hq

namespace HeightArray
variable (A : HeightArray G T) {i j s t r : ℕ}

def times : GoodLevels (T^5) (10*T) (T/4) (childBad G T A.I A.pick) where
  level := A.level
  zero := by obtain ⟨X,eq⟩ := A.time_ok; rw [← eq]; exact X.zero
  bound := by obtain ⟨X,eq⟩ := A.time_ok; rw [← eq]; exact X.bound
  good := by obtain ⟨X,eq⟩ := A.time_ok; rw [← eq]; exact X.good
  step := by obtain ⟨X,eq⟩ := A.time_ok; rw [← eq]; exact X.step

def entry (i t : ℕ) := A.I (A.level i t)
noncomputable def u (i t : ℕ) :=
  G.height T (i+1) (A.entry i t).left (A.entry i t).right
noncomputable def mu (i t : ℕ) :=
  min (A.u (i-1) (t-1)) (A.u (i+1) (t-1))

theorem nested (hs : s ≤ r) (hr : r ≤ 12*T) :
    (A.I r).left ≤ (A.I s).left ∧ (A.I s).right ≤ (A.I r).right := by
  induction r, hs using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ r sr ih =>
    have hr' := ih (by omega)
    have step := A.descent (r+1) (by omega) hr
    rw [Nat.add_sub_cancel] at step
    have inside := ColInterval.child_middle (by have := A.large; omega : 4 ≤ T)
      (A.gaps _ hr) (A.pick (r+1)).isLt
    rw [← step] at inside
    omega

theorem bounded (hs : s ≤ 12*T) :
    10 ≤ (A.I s).left ∧ (A.I s).right + 10 < q := by
  have := A.nested hs le_rfl
  have := A.left
  have := A.right
  omega

theorem long (hs : s ≤ 12*T) : (2^T)^2 ≤ (A.I s).right - (A.I s).left := by
  change (2^T)^2 ≤ (A.I s).gaps
  rw [A.gaps _ hs, levelGaps, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem level_le (hi : i < T^5) (ht : t ≤ 10*T) : A.level i t ≤ 12*T :=
  (A.times.bound _ hi _ ht).trans (by omega)

theorem level_pos (hi : i < T^5) (ht : 0 < t) (h : t ≤ 10*T) : 0 < A.level i t := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  exact (Nat.zero_le _).trans_lt (A.times.step i hi i hi (by omega) (by omega) t h)

theorem level_mono (hi : i < T^5) (hst : s ≤ t) (ht : t ≤ 10*T) :
    A.level i s ≤ A.level i t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    exact (ih (by omega)).trans (A.times.step i hi i hi (by omega) (by omega) t ht).le

theorem u_mono (hi : i < T^5) (hst : s ≤ t) (ht : t ≤ 10*T) :
    A.u i s ≤ A.u i t := by
  have incl := A.nested (A.level_mono hi hst ht) (A.level_le hi ht)
  exact G.height_mono T _ incl.1 incl.2

theorem mu_mono (hi : i+1 < T^5) (hst : s ≤ t) (ht : t ≤ 10*T) :
    A.mu i s ≤ A.mu i t :=
  min_le_min (A.u_mono (by omega) (Nat.sub_le_sub_right hst 1) (by omega))
    (A.u_mono hi (Nat.sub_le_sub_right hst 1) (by omega))

theorem u_spec (hi : i < T^5) (ht : t ≤ 10*T) :
    A.u i t ≤ T * gridDepth T n ∧ 2^(A.u i t) = layerScale G T i (A.entry i t) ∧
      ∃ r, G.Repeated (i+1) (A.entry i t).left (A.entry i t).right
        (repetitionCount T) (2^(A.u i t)) r := by
  have le := A.level_le hi ht
  have bound := A.bounded le
  exact G.height_spec A.large A.size (by have := A.rows; omega)
    (by unfold entry; omega) (A.long le)

theorem mu_bound (hi : i+1 < T^5) (ht : t ≤ 10*T) :
    A.mu i t ≤ T * gridDepth T n :=
  (min_le_right _ _).trans (A.u_spec hi (by omega : t-1 ≤ 10*T)).1

theorem entry_nested (hi : i < T^5) (hj : j < T^5) (le : i ≤ j+1) (ge : j ≤ i+1)
    (ht : 0 < t) (h : t ≤ 10*T) :
    let s := A.level i t
    let J := (A.I s).child (A.pick s).val
    J.left ≤ (A.entry j (t-1)).left ∧ (A.entry j (t-1)).right ≤ J.right := by
  have lev := A.level_le hi h
  have inc : A.level j (t-1) < A.level i t := by
    have inc := A.times.step _ hi _ hj le ge (t-1) (by omega)
    rw [Nat.sub_add_cancel ht] at inc
    exact inc
  have incl := A.nested (show A.level j (t-1) ≤ A.level i t - 1 by omega)
    (by omega : A.level i t - 1 ≤ 12*T)
  rw [A.descent _ (by omega) lev] at incl
  exact incl

theorem previous_scale (hi : i < T^5) (hj : j < T^5) (le : i ≤ j+1) (ge : j ≤ i+1)
    (ht : 0 < t) (h : t ≤ 10*T) :
    2^(A.u j (t-1)) ≤ childScale G T (A.entry i t) j (A.pick (A.level i t)) := by
  rw [(A.u_spec hj (by omega : t-1 ≤ 10*T)).2.1]
  have incl := A.entry_nested hi hj le ge ht h
  exact G.reversibleScale_mono _ _ incl.1 incl.2

theorem previous_min (hi : i+1 < T^5) (ht : 0 < t) (h : t ≤ 10*T) :
    let s := A.level i t
    2^(A.mu i t) ≤ childScale G T (A.entry i t) (i-1) (A.pick s) ∧
    2^(A.mu i t) ≤ childScale G T (A.entry i t) (i+1) (A.pick s) := by
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left _ _)).trans
    (A.previous_scale (by omega : i < T^5) (by omega : i-1 < T^5) (by omega) (by omega) ht h),
    (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans
    (A.previous_scale (by omega : i < T^5) hi (by omega) (by omega) ht h)⟩

/-- Convert the indexing of array layers into the grid's row indices. -/
theorem row_good (lo : 0 < i) (hi : i+1 < T^5) (ht : 0 < t) (h : t ≤ 10*T) :
    ¬ RankBad (fun s k => G.reversibleScale s
      ((A.entry i t).child k.val).left ((A.entry i t).child k.val).right (repetitionCount T))
        H (i+1) (A.pick (A.level i t)) := by
  have good := A.times.good i (by omega) (t-1) (by omega)
  rw [Nat.sub_add_cancel ht] at good
  intro bad
  apply good
  refine ⟨lo, hi, ?_⟩
  have b := bad.2.2
  unfold childScale layerScale
  simp only [times, Nat.sub_add_cancel lo, Nat.add_sub_cancel, entry] at b ⊢
  exact b

theorem entry_bounds (hi : i < T^5) (ht : t ≤ 10*T) :
    10 ≤ (A.entry i t).left ∧ (A.entry i t).right + 10 < q :=
  A.bounded (A.level_le hi ht)

theorem entry_gaps (hi : i < T^5) (ht : 0 < t) (h : t ≤ 10*T) :
    (A.entry i t).gaps = levelGaps T (A.level i t - 1 + 1) := by
  rw [Nat.sub_add_cancel (A.level_pos hi ht h)]
  exact A.gaps _ (A.level_le hi h)

theorem u_le_clog (hi : i < T^5) (ht : t ≤ 10*T) :
    A.u i t ≤ Nat.clog 2 n := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [(A.u_spec hi ht).2.1]
  unfold layerScale reversibleScale
  apply Finset.sup_le
  intro P hp
  obtain ⟨e,he,rfl⟩ := (mem_scales.mp hp).1
  exact Nat.pow_le_pow_right (by decide) he

theorem u_le_cube (hi : i < T^5) (ht : t ≤ 10*T) : A.u i t ≤ T^3 :=
  (A.u_le_clog hi ht).trans (Nat.clog_le_of_le_pow
    (Nat.lt_pow_of_log_lt (by decide) A.size).le)

theorem offers (lo : 0 < i) (hi : i+1 < T^5) (ht : 0 < t) (h : t ≤ 10*T) :
    G.Offers (i+1) (A.entry i t).left (A.entry i t).right (2^(A.u i t)) (2^(A.mu i t)) := by
  have row : i < T^5 := by omega
  have upper := A.entry_bounds row h
  obtain ⟨prev, next⟩ := A.previous_min hi ht h
  unfold childScale layerScale at prev next
  rw [Nat.sub_add_cancel lo] at prev
  rw [(A.u_spec row h).2.1]
  refine G.good_swaps (A.entry i t) A.large A.size (by omega) (by have := A.rows; omega)
    (by omega) (A.entry_gaps row ht h) _ (A.row_good lo hi ht h) (Nat.pow_pos (by decide)) ?_ next
  rw [Nat.add_sub_cancel]
  exact prev

theorem root_offers (lo : 0 < i) (hi : i+1 < T^5) (ht : 0 < t) (h : t ≤ 10*T) :
    G.Offers (i+1) (A.I (12*T)).left (A.I (12*T)).right (2^(A.u i t)) (2^(A.mu i t)) := by
  have row : i+1 < H := by have := A.rows; omega
  have lev := A.level_le (by omega : i < T^5) h
  obtain ⟨left,right⟩ := A.nested lev le_rfl
  have top : (A.I (12*T)).right < q := by have := A.right; omega
  have low : (A.I (A.level i t)).left < q := by
    have long := A.long lev
    have := Nat.pow_pos (n := 2) (Nat.pow_pos (n := T) (by decide : 0 < 2))
    omega
  obtain ⟨U,N,pow,dyad,pos,cap,size,primary,both⟩ := A.offers lo hi ht h
  refine ⟨U,N,pow,dyad,pos,cap,size,?_,fun sign => (both sign).extend row left low right top⟩
  exact Swaps.extend primary row left low right top

/-- The primary count and bin, in binary exponents, for the whole
initial interval. The last conjunct supplies the two sign alternatives. -/
theorem primary (lo : 0 < i) (hi : i+1 < T^5) (ht : 0 < t) (h : t ≤ 10*T) :
    ∃ e m : ℕ, e ≤ A.u i t ∧ m ≤ Nat.clog 2 n ∧
      2^(A.mu i t) ≤ 4 * (Nat.clog 2 n + 1) * 2^m ∧
      G.Primary (i+1) (A.I (12*T)).left (A.I (12*T)).right (2^e) (2^m) ∧
      ∀ sign, G.Swaps (i+1) (A.I (12*T)).left (A.I (12*T)).right
        ((2^(A.mu i t)+1)/2) (2^e) (2^(A.u i t)) sign := by
  obtain ⟨_,_,⟨e,_,rfl⟩,⟨m,rfl⟩,_,cap,size,first,both⟩ := A.root_offers lo hi ht h
  refine ⟨e,m,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cap,?_,size,first,both⟩
  obtain ⟨x,y,mem⟩ := first
  have sub : (univ.image x) ⊆ G.up (i+1) ∪ G.down (i+1) := by
    intro v hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    exact mem_union_left _ (mem k).1
  have hn := (card_le_card sub).trans (G.card_le _ (by have := A.rows; omega))
  rw [card_image_of_injective _ x.injective, card_univ, Fintype.card_fin] at hn
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hn.trans (Nat.le_pow_clog (by decide) _))

/-- The larger of the two neighboring scales can be used by itself
when only a single stock of tokens is required. -/
theorem groups (lo : 0 < i) (hi : i+1 < T^5) (adj : j+1 = i ∨ i+1 = j)
    (ht : 0 < t) (h : t ≤ 10*T) :
    G.TwoGroups (i+1) (A.entry i t).left (A.entry i t).right (G.stock (i+1) (j+1))
      (2^(A.u i t)) (2^(A.u j (t-1))) := by
  have row : i < T^5 := by omega
  have upper := A.entry_bounds row h
  have prev := A.previous_scale row (by omega : j < T^5) (by omega) (by omega) ht h
  rw [(A.u_spec row h).2.1]
  exact G.good_groups (A.entry i t) A.large A.size (by omega) (by have := A.rows; omega)
    (by omega) (A.entry_gaps row ht h) _ (A.row_good lo hi ht h) (by omega) prev

theorem primary_count {m : ℕ} (size : 2^(A.mu i t) ≤ 4*(Nat.clog 2 n + 1)*2^m) :
    A.mu i t ≤ m+T ∧ 2^(A.mu i t + T) ≤ 2^(2*T)*2^m := by
  have log : Nat.clog 2 n ≤ T^3 := Nat.clog_le_of_le_pow
    (Nat.lt_pow_of_log_lt (by decide) A.size).le
  have loss : 4*(Nat.clog 2 n + 1) ≤ 2^T := by
    have := bins_mul_eight A.large
    omega
  have count : A.mu i t ≤ m+T := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.add_comm, Nat.pow_add]
    exact size.trans (Nat.mul_le_mul_right _ loss)
  refine ⟨count, ?_⟩
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end HeightArray
end BDR.Sharp
