import BDR.GridHighLabels
import BDR.GridMany
import BDR.GridHighAssembly
import BDR.GridHighEstimates

/-!
# Ordering the labels of a high path

The code fixes the shape and numeric tests. A child moved to its own
representative keeps the primary label it had in its parent's
representative. This preserves each edge test, while the vertex tests
are taken directly from the child's new representative.
-/

namespace BDR.Sharp.Trajectory.HighConfig
open Finset Ordering

variable {n H q T : ℕ} {G : MarkedGrid n H q}
  {h row high : ℕ → ℕ} {pair : ℕ → Finset ℕ} {S I : Finset ℕ}

theorem Plan.values_inj : Function.Injective values := by
  intro a b he
  cases a
  cases b
  rw [Plan.mk.injEq]
  exact ⟨congrFun he 0,
    congrFun he 1,
    congrFun he 2,
    congrFun he 3,
    congrFun he 4,
    congrFun he 5,
    congrFun he 6,
    congrFun he 7,
    congrFun he 8,
    congrFun he 9,
    congrFun he 10,
    congrFun he 11,
    congrFun he 12,
    congrFun he 13,
    congrFun he 14,
    congrFun he 15,
    congrFun he 16,
    congrFun he 17⟩

variable {Z : HighConfig h row high pair S I} {P : Plan} {B : Finset ℕ}

private def before (P : Plan) (tag : ℕ → ℕ → Tag T) (i r : ℕ) :=
  decide (layer (tag (P.parent i) r)+1 = layer (tag i r))

private theorem par_lt (valid : P.Valid T Z) (i : ℕ) (pos : 0 < i) : P.parent i < i := by
  have := valid.attach
  unfold Plan.parent
  split <;> omega

private theorem order_edge {tag : ℕ → ℕ → Tag T} {f : ℕ → ℕ} {i : ℕ}
    (valid : P.Valid T Z) (pos : 0 < i)
    (link : Link P.parent tag (before P tag) i (f i) (f (P.parent i)))
    (raw : P.Edge T i (tag (P.parent i) (f (P.parent i))) (tag i (f (P.parent i)))) :
    let visit := fun j => superVisit T (f j) (layer (tag j (f j)))
    (visit (P.parent i)).Edge (visit i) ∨ (visit i).Edge (visit (P.parent i)) := by
  have dir := link.2 (par_lt valid i pos)
  simp only [before, decide_eq_true_eq] at dir
  dsimp only
  rw [link.1]
  rcases raw.adjacent with hx|hy
  · rw [if_pos hx] at dir
    rw [← hx]
    exact .inl (superVisit_edge T _ dir)
  · rw [if_neg (by omega)] at dir
    rw [← hy]
    exact .inr (superVisit_edge T _ dir)

private theorem ordered_of_shared (ht : 4096 ≤ T) (hq : 2^(3000*T) ≤ q)
    {ix : ℕ → ℕ} {sample : ∀ a, Sample G T (ix a)}
    (C : ∀ a, ConfigLabels (sample a)) (many : 2^(8*T) < B.card)
    (ids : ∀ i ∈ B, ix i = i)
    (inc : StrictMono h) (gap : ∀ j ∈ S, ∀ i ∈ I, h j+6 ≤ high i)
    (valid : P.Valid T Z) (shared : ∀ a ∈ B, (C a).P = P) :
    Nonempty (Ordered Z P T G) := by
  classical
  let tag (i r : ℕ) := (C r).tag i
  let bins (i r : ℕ) := (C r).bins i
  have hp (i) (_ : i < P.len+3) : P.parent i ≤ i := by
    have := valid.attach
    unfold Plan.parent
    split <;> omega
  have heights (r) (hr : r ∈ B) :
      P.packets ≤ ((range (P.len+3)).biUnion fun i => bins i r).card := by
    rw [← shared _ hr]
    exact (C r).many
  obtain ⟨f,inj,ok,color⟩ := order_many ht many valid.length valid.few tag P.parent (before P tag)
    bins hp (fun i _ => par_lt valid i) heights
  have eq (i) (hi : i < P.len+3) : (C (f i)).P = P := shared _ (ok i hi).1
  let x (i : ℕ) := tag i (f i)
  let rep (i : ℕ) := (sample (f i)).R
  let visit (i : ℕ) := superVisit T (f i) (layer (x i))
  let lo (i : ℕ) := (rep i).panelLo (layer (x i))
  let hi (i : ℕ) := (rep i).panelHi (layer (x i))
  have vtx (i) (h : i < P.len+3) : P.Vertex T i (x i) := by
    rw [← eq i h]
    exact (C (f i)).vertex i (by rw [eq i h]; exact h)
  have edge (i) (pos : 0 < i) (h : i < P.len+3) :
      P.Edge T i (x (P.parent i)) (tag i (f (P.parent i))) := by
    have parent := (hp i h).trans_lt h
    have e := eq _ parent
    have test := (C (f (P.parent i))).edge i pos (by rw [e]; exact h)
    rw [e] at test
    exact test
  have group (i) : ∃ p N, i < P.len+3 →
      Frame G (visit i) (lo i) (hi i) p N ∧ Grouped T p N (x i) := by
    by_cases h : i < P.len+3
    · have offer := (C (f i)).offer i (by rw [eq i h]; exact h)
      have small : layer (x i) < T^5 := (x i).1.isLt
      have g : gain (x i) < T^3+2 := (x i).2.1.isLt
      have c : count (x i) < T^3+2 := (x i).2.2.isLt
      obtain ⟨p,N,hl,hh,hc,frame⟩ := (rep i).frame ht (sample (f i)).A.size (sample (f i)).A.rows
        hq small (show gain (x i) ≤ T^3+1 by omega) (vtx i h).raw (by omega) offer
      refine ⟨p,N,fun _ => ⟨?_,hl,hh,hc⟩⟩
      have changeVisit : superVisit T (ix (f i)) (layer (x i)) = visit i := by
        unfold visit
        rw [ids _ (ok i h).1]
      rw [changeVisit] at frame
      exact frame
    · exact ⟨0,0,fun p => (h p).elim⟩
  choose p N grouped using group

  let all := (range (P.len+3)).biUnion (fun i => bins i (f i))
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq
    (show (P.packets+3)/4 ≤ all.card by unfold all; omega)
  have sv : P.v < P.len+3 := by have := valid.sign; have := valid.suffix; omega
  have vr : layer (x P.v)+1 < H := by
    have hr := (sample (f P.v)).A.rows
    have hy : layer (x P.v) < T^5 := (x P.v).1.isLt
    omega
  have lim := (rep P.v).in_panel (by omega : 1 ≤ T) hq vr ((rep P.v).hc _ (rep P.v).hb)
  refine ⟨{
    valid := valid
    inc := inc
    gap := gap
    tag := x
    p := p
    N := N
    visit := visit
    lo := lo
    hi := hi
    layerEq := fun _ _ => rfl
    frame := fun i h => (grouped i h).1
    grouped := fun i h => (grouped i h).2
    sep := ?_
    edges := fun i pos h => order_edge valid pos (ok i h).2 (edge i pos h)
    vertex := vtx
    edge := ?_
    panel := (rep P.v).panelInterval (rep P.v).b
    signLeft := lim.1
    signRight := lim.2
    signs := ?_
    bins := A
    many := by omega
    few := by have := valid.few; omega
    packets := ?_
  }⟩
  · intro i j si sj ne
    exact superVisit_separated T _ _ (fun e => ne (inj (mem_range.mpr si) (mem_range.mpr sj) e))
  · intro i pos h
    have test := edge i pos h
    rw [← (ok i h).2.1] at test
    exact test
  · have test := (C (f P.v)).signs
    rw [eq P.v sv] at test
    exact test
  · intro j hj
    obtain ⟨i,si,member⟩ := mem_biUnion.mp (sub hj)
    have s := mem_range.mp si
    obtain ⟨u,upper,part,pack⟩ := (C (f i)).packets i (by rw [eq i s]; exact s) j member
    rw [eq i s] at upper
    exact ⟨i,u,s,upper,part,pack⟩

/-- Many representatives passing a high-path test give a single
ordered tree satisfying every one of the same numeric tests. -/
theorem ordered_of_labels (ht : 4096 ≤ T) (hq : 2^(3000*T) ≤ q)
    (many : 2^(9*T) < B.card) (F : ∀ a ∈ B, Sample G T a)
    (labels : ∀ a (ha : a ∈ B), Nonempty (ConfigLabels (F a ha))) :
    ∃ a, ∃ ha : a ∈ B, ∃ W : ConfigLabels (F a ha), Nonempty (Ordered W.Z W.P T G) := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
  let ix := fun r => if r ∈ B then r else a
  have mem (r) : ix r ∈ B := by
    unfold ix
    split <;> assumption
  let sample := fun r => F (ix r) (mem r)
  let C : ∀ r, ConfigLabels (sample r) := fun r => Classical.choice (labels _ _)
  let code := fun r j => (⟨(C r).P.values j,(C r).valid.code j⟩ : Fin (T^4))
  obtain ⟨z,_,I,sub,big,same⟩ := same_code ht many code
  have shared (r) (hr : r ∈ I) : (C r).P = (C z).P := by
    apply Plan.values_inj
    funext j
    exact congrArg Fin.val (congrFun (same r hr) j)
  exact ⟨ix z,mem z,C z,ordered_of_shared ht hq C big
    (fun r hr => if_pos (sub hr)) (C z).inc (C z).gap (C z).valid shared⟩

/-- Combining the common shape, ordered placement and both correction
families bounds the total number of samples with such labels. -/
theorem labels_bound (ht : 4096 ≤ T) (hq : 2^(3000*T) ≤ q) (no : ¬G.HasExchange)
    (F : ∀ a ∈ B, Sample G T a)
    (labels : ∀ a (ha : a ∈ B), Nonempty (ConfigLabels (F a ha))) :
    B.card ≤ 2^(9*T) := by
  by_contra! many
  obtain ⟨_,_,_,⟨W⟩⟩ := ordered_of_labels ht hq many F labels
  exact no (W.exchange ht (W.estimates ht))

end BDR.Sharp.Trajectory.HighConfig
