import BDR.GridSwaps
import BDR.GridGrowth
import BDR.GridOrder

/-! Repetition of all offered types, first inside a panel and then
on both sides of that panel in one superblock. -/
open Finset
namespace BDR.Sharp
variable {n H q T a : ℕ}

def MarkedGrid.restrictStock (G : MarkedGrid n H q) (i : ℕ) (I : ColInterval) :
    GridGrowth.Stock where
  tokens side := (if side then G.up i else G.down i).filter fun v =>
    i < H ∧ G.mark i I.left ≤ G.pos i v ∧ G.pos i v ≤ G.mark i I.right
  pos := G.pos i
  disjoint := by
    apply Finset.disjoint_left.mpr
    intro v h k
    simp only [Bool.false_eq_true,↓reduceIte,mem_filter] at h k
    exact Finset.disjoint_left.mp (G.disjoint i h.2.1) h.1 k.1

/-- The fields specify a layer and three dyadic exponents. The three
kinds are primary gains, both signs, and triples. -/
abbrev Catalogue (T : ℕ) :=
  Fin 3 × Fin (T^5) × Fin (T^3+2) × Fin (T^3+2) × Fin (T^3+2)

def MarkedGrid.offered (G : MarkedGrid n H q) (I : ColInterval) (τ : Catalogue T) : Prop :=
  let (kind,i,x,y,z) := τ
  let S := G.restrictStock (i.val+1) I
  if kind = 0 then G.Primary (i.val+1) I.left I.right (2^x.val) (2^y.val)
  else if kind = 1 then S.Signs x.val y.val
  else S.Triples x.val y.val z.val

structure Representative (G : MarkedGrid n H q) (T a : ℕ) where
  b : ℕ
  c : ℕ → ℕ
  ha : a < 2^(10*T)
  hb : b < 2^(5*T)
  hc : ∀ j, j < 2^(5*T) → c j < 2^(8*T)
  primary : ∀ i U N, i < T^5 → U ≤ T^3+1 → N ≤ T^3+1 →
    (let I := initialInterval T a b (c b); G.Primary (i+1) I.left I.right (2^U) (2^N)) →
    ∃ L R : Finset ℕ, 2^(2*T) ≤ L.card ∧ 2^(2*T) ≤ R.card ∧
      (∀ j ∈ L, j < b) ∧ (∀ j ∈ R, b < j ∧ j < 2^(5*T)) ∧
      ∀ j ∈ L ∪ R, let J := initialInterval T a j (c j)
                   G.Primary (i+1) J.left J.right (2^U) (2^N)
  frequent : ∀ τ : Catalogue T, G.offered (initialInterval T a b (c b)) τ →
    ∃ S : Finset ℕ, 2^(5*T) ≤ S.card ∧
      ∀ k ∈ S, k < 2^(8*T) ∧ G.offered (initialInterval T a b k) τ

private theorem catalogue_size (ht : 64 ≤ T) :
    Fintype.card (Catalogue T) ≤ 2^(2*T) := by
  have large : T^16 ≤ 2^(2*T) := by
    induction T,ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      have step : 16 * (t+1) ≤ 17 * t := by omega
      have h := Nat.pow_le_pow_left step 16
      rw [Nat.mul_pow, Nat.mul_pow] at h
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16^16)
      refine h.trans ?_
      rw [Nat.mul_succ 2 t,Nat.pow_add]
      calc
        17^16*t^16 ≤ (16^16 * 2^2) * 2^(2*t) :=
          Nat.mul_le_mul (by decide) ih
        _ = _ := by ring
  simp only [Catalogue, Fintype.card_prod, Fintype.card_fin]
  have h : T^3+2 ≤ 2*T^3 := by
    have : T ≤ T^3 := Nat.le_pow (by decide)
    omega
  refine le_trans (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_left (T^5) (Nat.mul_le_mul h (Nat.mul_le_mul h h)))) ?_
  calc
    _ = 24*T^14 := by ring
    _ ≤ T^2*T^14 := Nat.mul_le_mul_right _ ((show 24 ≤ T by omega).trans (Nat.le_pow (by decide)))
    _ = T^16 := by rw [← Nat.pow_add]
    _ ≤ _ := large

private theorem repeat_offers {L N : ℕ} (offers : ℕ → Catalogue T → Prop)
    (large : 2*L*Fintype.card (Catalogue T) < N) :
    ∃ b < N, ∀ τ, offers b τ →
      ∃ X Y : Finset ℕ, L ≤ X.card ∧ L ≤ Y.card ∧ (∀ i ∈ X, i < b) ∧
        (∀ j ∈ Y, b < j ∧ j < N) ∧ ∀ j ∈ X ∪ Y, offers j τ := by
  classical
  let S (τ) := (range N).filter fun j => offers j τ
  let key (_ : ℕ) := ()
  let flags (τ) := S τ \ Ordering.trim L key (S τ)
  have bound (τ) : (flags τ).card ≤ 2*L := by
    have h := Ordering.trim_loss L key (S τ)
    have sz := card_sdiff_add_card_eq_card
      (show Ordering.trim L key (S τ) ⊆ S τ from filter_subset _ _)
    simp only [Fintype.card_unit,Nat.mul_one] at h
    unfold flags
    omega
  have small : (univ.biUnion flags).card < (range N).card := by
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_le_of_lt (sum_le_sum (g := fun _ => 2*L) fun τ _ => bound τ)
    simpa [Nat.mul_comm] using large
  obtain ⟨b,hb,hclear⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨b,mem_range.mp hb,?_⟩
  intro τ h
  have hx : b ∈ Ordering.trim L key (S τ) := by
    by_contra miss
    exact hclear (mem_biUnion.mpr ⟨τ,mem_univ _,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb,h⟩,miss⟩⟩)
  obtain ⟨_,lo,hi⟩ := mem_filter.mp hx
  refine ⟨_,_,lo,hi,fun j hj => (mem_filter.mp hj).2.2,fun j hj =>
    ⟨(mem_filter.mp hj).2.2,mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1⟩,?_⟩
  intro j hj
  rcases mem_union.mp hj with h|h <;> exact (mem_filter.mp (mem_filter.mp h).1).2

private theorem enough {e : ℕ} (ht : 64 ≤ T) :
    2 * 2^(e*T) * Fintype.card (Catalogue T) < 2^((e+3)*T) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (catalogue_size ht))
  rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ', Nat.add_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- Each superblock has a representative in which every recorded type
reappears frequently, without fixing any individual gains. -/
theorem representative (G : MarkedGrid n H q) (ht : 64 ≤ T)
    (ha : a < 2^(10*T)) : Nonempty (Representative G T a) := by
  have panel (b : ℕ) := repeat_offers
    (fun k τ => G.offered (initialInterval T a b k) τ) (enough (e := 5) ht)
  choose c hc reps using panel
  obtain ⟨b,hb,copies⟩ := repeat_offers
    (fun j τ => G.offered (initialInterval T a j (c j)) τ) (enough (e := 2) ht)
  refine ⟨⟨b,c,ha,hb,fun j _ => hc j,?_,?_⟩⟩
  · intro i U N hi hU hN offered
    let τ : Catalogue T := (0,⟨i,hi⟩,⟨U,by omega⟩,⟨N,by omega⟩,⟨0,by omega⟩)
    exact copies τ offered
  · intro τ offer
    obtain ⟨X,Y,hX,_,less,_,ok⟩ := reps b τ offer
    exact ⟨X,hX,fun j hj => ⟨(less _ hj).trans (hc b),ok _ (mem_union_left Y hj)⟩⟩

end BDR.Sharp
