import BDR.GridCorrections
import BDR.GridFailure
import BDR.GridPrimary

/-!
# Sign corrections at one visit

Either sign gives an injective list of swaps. Each sublist can be
selected independently, and its cost equals the sum of its magnitudes.
-/

open Finset
namespace BDR.Sharp
variable {n H q T a i m Y : ℕ} {G : MarkedGrid n H q}
variable {U : Type*} [DecidableEq U] {σ : U → ℤ} {v : U}
variable {row lo hi : U → ℕ} {B D₀ X : ℝ}

/-- One signed list, with each entry represented by its own selection. -/
structure SignList (G : MarkedGrid n H q) (i l h m Y : ℕ) (ε : ℤ) where
  value : Fin (2^m) → ℕ
  pos : ∀ j, 0 < value j
  cap : ∀ j, value j ≤ 2^Y
  piece : Fin (2^m) → GridSelection
  valid : ∀ j, (piece j).Funded (G.pos i) (G.up i) (G.down i) l h
    (ε * value j) (value j)
  small : ∀ j, (piece j).support.card ≤ 2
  disjoint : ∀ j k, j ≠ k → Disjoint (piece j).support (piece k).support

theorem SignList.sublist {l h : ℕ} {ε : ℤ} (s : SignList G i l h m Y ε)
    (S : Finset (Fin (2^m))) :
    ∃ p : GridSelection, p.Funded (G.pos i) (G.up i) (G.down i) l h
      (ε * (∑ j ∈ S, s.value j : ℕ)) (∑ j ∈ S, s.value j : ℕ) := by
  obtain ⟨p,_,ok⟩ := GridSelection.bundle S (g := fun j => ε * s.value j)
    (w := fun j => (s.value j : ℝ)) (W := fun j => (s.piece j).support)
    (fun j _ => ⟨s.piece j,Subset.rfl,s.valid j⟩)
    (fun j _ k _ => s.disjoint j k)
  refine ⟨p, ?_⟩
  rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  exact ok

private theorem single_antitone {pos : ℕ → ℕ} {x y : ℕ} (h : pos y ≤ pos x) :
    Antitone ((GridSelection.single x y).profile pos) := by
  intro s t hst
  simp only [GridSelection.profile, GridSelection.single, sum_singleton]
  omega

private theorem signList_of_tokens {l h : ℕ} {ε : ℤ}
    (rowok : i < H) (eps : ε = 1 ∨ ε = -1) (x y : Fin (2^m) → ℕ)
    (hx : Function.Injective x) (hy : Function.Injective y) (d : Fin (2^m) → ℕ)
    (mem : ∀ j, x j ∈ G.up i ∧ y j ∈ G.down i ∧
      l ≤ G.pos i (x j) ∧ G.pos i (x j) ≤ h ∧ l ≤ G.pos i (y j) ∧ G.pos i (y j) ≤ h)
    (gain : ∀ j, 0 < d j ∧ d j ≤ 2^Y ∧
      (G.pos i (y j) : ℤ) - G.pos i (x j) = ε * d j) :
    Nonempty (SignList G i l h m Y ε) := by
  refine ⟨⟨d, fun j => (gain j).1, fun j => (gain j).2.1,
    fun j => GridSelection.single (x j) (y j), ?_, ?_, ?_⟩⟩
  · intro j
    obtain ⟨mx,my,xl,xh,yl,yh⟩ := mem j
    have inside : (GridSelection.single (x j) (y j)).Inside (G.pos i) (G.up i)
        (G.down i) l h := by
      simp [GridSelection.Inside, GridSelection.single, mx, my, xl, xh, yl, yh]
    have mono : Monotone ((GridSelection.single (x j) (y j)).profile (G.pos i)) ∨
        Antitone ((GridSelection.single (x j) (y j)).profile (G.pos i)) := by
      rcases le_total (G.pos i (x j)) (G.pos i (y j)) with le|le
      · exact Or.inl (GridSelection.single_profile_mono le)
      · exact Or.inr (single_antitone le)
    have valid := GridSelection.funded_of_mono inside mono
    rw [GridSelection.single_gain, (gain j).2.2] at valid
    rcases eps with rfl|rfl <;> simpa using valid
  · intro j
    simp only [GridSelection.support, GridSelection.single]
    exact (card_union_le _ _).trans (by simp)
  · intro j k ne
    have across (a b) : x a ≠ y b := by
      intro e
      have mv := (mem a).1
      rw [e] at mv
      exact disjoint_left.mp (G.disjoint i rowok) mv (mem b).2.1
    simp [GridSelection.support, GridSelection.single, hx.ne ne.symm, hy.ne ne.symm,
      across k j, (across j k).symm]

theorem MarkedGrid.signList {I : ColInterval} {l h : ℕ} (rowok : i < H)
    (hl : l ≤ G.mark i I.left) (hh : G.mark i I.right ≤ h)
    (both : (G.restrictStock i I).Signs m Y) {ε : ℤ} (eps : ε = 1 ∨ ε = -1) :
    Nonempty (SignList G i l h m Y ε) := by
  rcases eps with rfl|rfl
  · obtain ⟨x,y,hx,hy,ok⟩ := both true
    simp only [MarkedGrid.restrictStock, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      mem_filter] at ok
    refine signList_of_tokens rowok (.inl rfl) x y hx hy
      (fun j => G.pos i (y j) - G.pos i (x j)) ?_ ?_
    · intro j
      obtain ⟨⟨mx,_,xl,xh⟩,⟨my,_,yl,yh⟩,_⟩ := ok j
      exact ⟨mx,my,hl.trans xl,xh.trans hh,hl.trans yl,yh.trans hh⟩
    · intro j
      have := ok j
      simp only [one_mul]
      omega
  · obtain ⟨x,y,hx,hy,ok⟩ := both false
    simp only [MarkedGrid.restrictStock, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      mem_filter] at ok
    refine signList_of_tokens rowok (.inr rfl) y x hy hx
      (fun j => G.pos i (y j) - G.pos i (x j)) ?_ ?_
    · intro j
      obtain ⟨⟨mx,_,xl,xh⟩,⟨my,_,yl,yh⟩,_⟩ := ok j
      exact ⟨my,mx,hl.trans yl,yh.trans hh,hl.trans xl,xh.trans hh⟩
    · intro j
      have := ok j
      simp only [neg_one_mul]
      omega

/-- Condition (S6). The sign choice absorbs the sign of the vertex. -/
theorem MarkedGrid.sequences {I : ColInterval}
    (hs : σ v = 1 ∨ σ v = -1) (rowok : i < H) (hv : row v = i)
    (hl : lo v ≤ G.mark i I.left) (hh : G.mark i I.right ≤ hi v)
    (both : (G.restrictStock i I).Signs m Y)
    (supply : B^40 * D₀ ≤ (2 : ℝ)^m) (cap : (2 : ℝ)^Y ≤ X) :
    GridSequences σ v B D₀ X (Available G row lo hi) := by
  intro τ hτ
  have eps : σ v * τ = 1 ∨ σ v * τ = -1 := by
    rcases hs with h|h <;> rcases hτ with rfl|rfl <;> simp [h]
  obtain ⟨s⟩ := MarkedGrid.signList rowok hl hh both eps
  refine ⟨2^m,s.value,by simpa using supply,fun j => ⟨s.pos j,?_⟩,?_⟩
  · exact le_trans (by exact_mod_cast s.cap j : (s.value j : ℝ) ≤ 2^Y) cap
  · intro S
    dsimp only
    intro u
    by_cases eq : u = v
    · subst u
      simp only [↓reduceIte,hv]
      exact s.sublist S
    · simp only [if_neg eq]
      exact ⟨_,GridSelection.empty_funded _ _ _ _ _⟩

theorem Representative.sequences (R : Representative G T a) (ht : 1 ≤ T)
    (hq : 2^(3000*T) ≤ q) (hs : σ v = 1 ∨ σ v = -1) (rowok : i+1 < H)
    (hv : row v = i+1) (hl : lo v = R.panelLo i) (hh : hi v = R.panelHi i)
    (both : (G.restrictStock (i+1) (R.panelInterval R.b)).Signs m Y)
    (supply : B^40 * D₀ ≤ (2 : ℝ)^m) (cap : (2 : ℝ)^Y ≤ X) :
    GridSequences σ v B D₀ X (Available G row lo hi) := by
  obtain ⟨l,h⟩ := R.in_panel ht hq rowok (R.hc _ R.hb)
  exact MarkedGrid.sequences hs rowok hv (hl.le.trans l) (h.trans hh.ge) both supply cap

end BDR.Sharp
