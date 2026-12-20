import BDR.GridHeights
import BDR.GridPanels
import BDR.GridCommon
import BDR.GridVisits
import BDR.EqualSums
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Descent through two times in a representative

Copies of a primary type on the same side of the chosen panel can
be combined into one list. If the bin at the later time were small,
each list would be at least as long as the other list's gain bound.
The two-list lemma would yield an exchange on the two adjacent rows.
-/

namespace BDR.Sharp
open Finset
variable {n H q T a b i N U M V : ℕ} {G : MarkedGrid n H q}

namespace MarkedGrid

theorem Primary.combine (G : MarkedGrid n H q) (hi : i < H) (hb : b < q)
    (J : Fin M → ColInterval)
    (inside : ∀ j, a ≤ (J j).left ∧ (J j).left ≤ (J j).right ∧ (J j).right ≤ b)
    (sep : ∀ j k, j < k → (J j).right < (J k).left)
    (lists : ∀ j, G.Primary i (J j).left (J j).right U N) :
    G.Primary i a b U (M*N) := by
  unfold Primary Swaps at lists
  choose x y ok using lists
  simp only [ite_true] at ok
  let e : Fin (M*N) ≃ Fin M × Fin N := finProdFinEquiv.symm
  have inj (f : Fin M → Fin N ↪ ℕ)
      (bounds : ∀ j t, G.mark i (J j).left ≤ G.pos i (f j t) ∧
        G.pos i (f j t) ≤ G.mark i (J j).right) :
      Function.Injective (fun z : Fin M × Fin N => f z.1 z.2) := by
    have lt (j k) (h : j < k) (s t : Fin N) : G.pos i (f j s) < G.pos i (f k t) :=
      (bounds j s).2.trans_lt ((G.strict i _ _ hi (sep _ _ h)
        ((inside k).2.1.trans_lt ((inside k).2.2.trans_lt hb))).trans_le (bounds k t).1)
    rintro ⟨j,s⟩ ⟨k,t⟩ (eq : f j s = f k t)
    rcases lt_trichotomy j k with h|rfl|h
    · exact ((lt j k h s t).ne (congrArg (G.pos i) eq)).elim
    · rw [(f j).injective eq]
    · exact ((lt k j h t s).ne (congrArg (G.pos i) eq.symm)).elim
  have xi := inj x (by intro j t; have := ok j t; omega)
  have yi := inj y (by intro j t; have := ok j t; omega)
  refine ⟨⟨_,xi.comp e.injective⟩,⟨_,yi.comp e.injective⟩,fun t => ?_⟩
  obtain ⟨hx,hy,l,r,g⟩ := ok (e t).1 (e t).2
  obtain ⟨la,lr,rb⟩ := inside (e t).1
  exact ⟨hx,hy,(G.mark_mono hi la (lr.trans_lt (rb.trans_lt hb))).trans l,
    r.trans (G.mark_mono hi rb hb), g⟩

/-- Each subset of the primary list realizes its summed gain in the window. -/
theorem Primary.gains (h : G.Primary i a b U N) :
    ∃ f : Fin N → ℕ, (∀ t, 0 < f t ∧ f t ≤ U) ∧
      ∀ A : Finset (Fin N), ∃ p, G.Realizes ⟨i,a,b⟩ p (∑ t ∈ A, f t) := by
  obtain ⟨x,y,ok⟩ := h
  simp only [ite_true] at ok
  let f (t : Fin N) := G.pos i (y t) - G.pos i (x t)
  refine ⟨f, fun t => ?_, fun A => ?_⟩
  · have := ok t
    unfold f
    omega
  have mem (t : Fin N) (_ : t ∈ A) : x t ∈ G.up i ∧ y t ∈ G.down i ∧
      G.mark i a ≤ G.pos i (x t) ∧ G.pos i (x t) < G.pos i (y t) ∧
      G.pos i (y t) ≤ G.mark i b := by
    obtain ⟨hx,hy,l,r,g⟩ := ok t
    exact ⟨hx,hy,l,by omega,r⟩
  obtain ⟨p,inside,gain,prof⟩ := GridSelection.forward _ _ _ x y A x.injective y.injective mem rfl
  exact ⟨p,inside,gain,fun s _ => prof s⟩

theorem exchange_of_primary {c d : ℕ} (ht : G.Primary i a b U N)
    (hl : G.Primary (i+1) c d V M) (hi : 0 < i) (hi' : i+2 < H)
    (hc : 0 < c) (hcd : c ≤ d) (gap : d+2 ≤ a) (hab : a ≤ b) (hb : b+1 < q)
    (hu : 0 < U) (hv : 0 < V) (hn : V ≤ N) (hm : U ≤ M) :
    G.HasExchange := by
  obtain ⟨f,hf,earnf⟩ := ht.gains
  obtain ⟨g,hg,earng⟩ := hl.gains
  obtain ⟨A,B,ha,_,eq⟩ := BDR.two_lists_equal_sum f g hu hv hn hm hf hg
  have pos := Finset.sum_pos (fun j _ => (hf j).1) ha
  have bot := earng B
  rw [← eq] at bot
  apply G.two_visits _ _ _ pos (earnf A) bot
  · unfold GridVisit.Interior
    dsimp
    omega
  · unfold GridVisit.Interior
    dsimp
    omega
  · exact ⟨rfl,gap⟩

end MarkedGrid

namespace Representative
variable (R : Representative G T a)

def panelInterval (j : ℕ) : ColInterval := initialInterval T a j (R.c j)

def cut := (R.panelInterval R.b).left

theorem panel_bounds (ht : 1 ≤ T) (hq : 2^(3000*T) ≤ q) {j : ℕ} (hj : j < 2^(5*T)) :
    10 ≤ (R.panelInterval j).left ∧ (R.panelInterval j).left ≤ (R.panelInterval j).right ∧
      (R.panelInterval j).right + 10 < q := by
  obtain ⟨l,r⟩ := initialInterval_bounds ht R.ha hj (R.hc _ hj)
  exact ⟨l, Nat.le_add_right _ _, r.trans_le hq⟩

theorem panel_sep {j k : ℕ} (hj : j < 2^(5*T)) (le : j < k) :
    (R.panelInterval j).right + 10 < (R.panelInterval k).left :=
  initialInterval_sep hj (R.hc _ hj) (Or.inr ⟨rfl,Or.inl le⟩)

private theorem concat {S : Finset ℕ} {l r : ℕ} (hi : i < H) (hr : r < q)
    (size : 2^(2*T) ≤ S.card)
    (range : ∀ j ∈ S, j < 2^(5*T))
    (bounds : ∀ j ∈ S, l ≤ (R.panelInterval j).left ∧ (R.panelInterval j).right ≤ r)
    (primary : ∀ j ∈ S, G.Primary i (R.panelInterval j).left (R.panelInterval j).right U N) :
    G.Primary i l r U (2^(2*T)*N) := by
  let f : Fin (2^(2*T)) ↪o ℕ := (Fin.castLEOrderEmb size).trans (S.orderEmbOfFin rfl)
  have mem (j) : f j ∈ S := S.orderEmbOfFin_mem rfl (Fin.castLE size j)
  apply MarkedGrid.Primary.combine G hi hr (fun j => R.panelInterval (f j))
  · intro j
    obtain ⟨left,right⟩ := bounds (f j) (mem j)
    exact ⟨left,Nat.le_add_right _ _,right⟩
  · intro j k h
    exact (Nat.le_add_right _ 10).trans_lt (R.panel_sep (range _ (mem j)) (f.strictMono h))
  · exact fun j => primary _ (mem j)

/-- The whole copied list is available on either side of a fixed cut. -/
theorem copies (ht : 1 ≤ T) (hq : 2^(3000*T) ≤ q)
    (hi : i < T^5) (hrow : i+1 < H) (hu : U ≤ T^3+1) (hn : N ≤ T^3+1)
    (p : G.Primary (i+1) (R.panelInterval R.b).left (R.panelInterval R.b).right (2^U) (2^N)) :
    G.Primary (i+1) 1 (R.cut-2) (2^U) (2^(2*T)*2^N) ∧
    G.Primary (i+1) R.cut (q-2) (2^U) (2^(2*T)*2^N) := by
  obtain ⟨L,D,hl,hd,earlier,later,realize⟩ := R.primary _ _ _ hi hu hn p
  have base := R.panel_bounds ht hq R.hb
  have cutLow : 10 ≤ R.cut := base.1
  have cutHigh : R.cut + 10 < q := (Nat.add_le_add_right base.2.1 10).trans_lt base.2.2
  constructor
  · refine R.concat hrow (by omega) hl (fun j hj => (earlier j hj).trans R.hb) ?_
      (fun j hj => realize j (mem_union_left _ hj))
    intro j hj
    have hj' := earlier j hj
    have left := (R.panel_bounds ht hq (hj'.trans R.hb)).1
    have right : (R.panelInterval j).right + 10 < R.cut := R.panel_sep (hj'.trans R.hb) hj'
    omega
  · refine R.concat hrow (by omega) hd (fun j hj => (later j hj).2) ?_
      (fun j hj => realize j (mem_union_right _ hj))
    intro j hj
    obtain ⟨hj',upper⟩ := later j hj
    have left := R.panel_sep R.hb hj'
    have right := (R.panel_bounds ht hq upper).2.2
    unfold cut
    omega

end Representative

namespace HeightArray
variable (A : HeightArray G T) (R : Representative G T a)
variable {t x y e m : ℕ}

theorem copied_primary (hq : 2^(3000*T) ≤ q)
    (root : A.I (12*T) = R.panelInterval R.b)
    (hi : i < T^5) (ht : t ≤ 10*T) (he : e ≤ A.u i t) (hm : m ≤ Nat.clog 2 n)
    (size : 2^(A.mu i t) ≤ 4*(Nat.clog 2 n + 1)*2^m)
    (p : G.Primary (i+1) (A.I (12*T)).left (A.I (12*T)).right (2^e) (2^m)) :
    G.Primary (i+1) 1 (R.cut-2) (2^e) (2^(A.mu i t + T)) ∧
    G.Primary (i+1) R.cut (q-2) (2^e) (2^(A.mu i t + T)) := by
  have large := A.large
  have rows := A.rows
  have cap := he.trans (A.u_le_cube hi ht)
  have count := hm.trans (Nat.clog_le_of_le_pow (Nat.lt_pow_of_log_lt (by decide) A.size).le)
  rw [root] at p
  obtain ⟨left,right⟩ := R.copies (by omega) hq hi (by omega) (by omega) (by omega) p
  have enough := (A.primary_count size).2
  exact ⟨MarkedGrid.Swaps.trim left enough, MarkedGrid.Swaps.trim right enough⟩

/-- The first inequality of (20), for any primary bin meeting the
count guarantee at the later time. The minimizing neighbor y is
itself interior, so its preceding primary offer can also be copied. -/
theorem drop_bin (hq : 2^(3000*T) ≤ q)
    (root : A.I (12*T) = R.panelInterval R.b) (no : ¬G.HasExchange)
    (hx : 2 ≤ x) (hx' : x+2 < T^5) (ht : t+2 ≤ 10*T)
    (adj : GridGrowth.Neighbors x y) (eq : A.u y (t+1) = A.mu x (t+2))
    (he : e ≤ A.u x (t+2)) (hm : m ≤ Nat.clog 2 n)
    (size : 2^(A.mu x (t+2)) ≤ 4*(Nat.clog 2 n + 1)*2^m)
    (p : G.Primary (x+1) (A.I (12*T)).left (A.I (12*T)).right (2^e) (2^m)) :
    A.mu y (t+1) + T < e := by
  by_contra! small
  apply no
  unfold GridGrowth.Neighbors at adj
  have hy : y+1 < T^5 := by omega
  obtain ⟨e',m',he',hm',size',p',_⟩ := A.primary (by omega : 0 < y) hy (by omega : 0 < t+1)
    (by omega)
  obtain ⟨L,R'⟩ := A.copied_primary R hq root (by omega) ht he hm size p
  obtain ⟨L',D⟩ := A.copied_primary R hq root (by omega) (by omega) he' hm' size' p'
  have a₁ : 2^e' ≤ 2^(A.mu x (t+2) + T) := Nat.pow_le_pow_right (by decide) (by omega)
  have a₂ : 2^e ≤ 2^(A.mu y (t+1) + T) := Nat.pow_le_pow_right (by decide) small
  have rows := A.rows
  have large := A.large
  have base := R.panel_bounds (by omega) hq R.hb
  have cutLow : 10 ≤ R.cut := base.1
  have cutHigh : R.cut + 10 < q := (Nat.add_le_add_right base.2.1 10).trans_lt base.2.2
  rcases adj with rfl|rfl
  · exact MarkedGrid.exchange_of_primary R' L' (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (Nat.pow_pos (by decide))
      (Nat.pow_pos (by decide)) a₁ a₂
  · exact MarkedGrid.exchange_of_primary D L (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (Nat.pow_pos (by decide))
      (Nat.pow_pos (by decide)) a₂ a₁

/-- Binary heights therefore increase by more than T across two steps.
This constructs the regular array used in the trajectory argument. -/
theorem regular (hq : 2^(3000*T) ≤ q)
    (root : A.I (12*T) = R.panelInterval R.b) (no : ¬G.HasExchange) :
    GridCommon.Regular T (gridDepth T n) (T^5) A.u := by
  constructor
  · intro x t hx ht
    rw [Nat.mul_comm]
    exact (A.u_spec hx (by omega)).1
  · intro x s t hx hst ht
    exact A.u_mono hx hst (by omega)
  · intro x y t hx hx' ht adj eq
    obtain ⟨e,m,he,hm,size,p,_⟩ :=
      A.primary (by omega : 0 < x) (by omega) (by omega : 0 < t+2) (by omega)
    exact (A.drop_bin R hq root no hx hx' (by omega) adj eq he hm size p).trans_le he

end HeightArray

/-- Every representative of an exchange-free grid has a height array
rooted at its selected initial interval and satisfying the descent bound. -/
theorem Representative.regular_array (R : Representative G T a)
    (ht : 16 ≤ T) (hn : Nat.log 2 n + 1 ≤ T^3) (hh : T^5+2 ≤ H)
    (hq : 2^(3000*T) ≤ q) (no : ¬G.HasExchange) :
    ∃ A : HeightArray G T, A.I (12*T) = R.panelInterval R.b ∧
      GridCommon.Regular T (gridDepth T n) (T^5) A.u := by
  obtain ⟨A,root⟩ := exists_heightArray G ht hn hh hq R.ha R.hb (R.hc _ R.hb)
  exact ⟨A,root,A.regular R hq root no⟩

end BDR.Sharp
