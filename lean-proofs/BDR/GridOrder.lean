import BDR.PacketList

/-!
# Ordering visits in separate superblocks

Number the positions of a rooted tree with each parent earlier than its
children. At each position every representative carries a state. The
state can record the local primary type and the colors promised by the
subtree. It suffices to keep the state at the child unchanged when
moving from the representative selected for the parent to a new one.

Prune the representatives once per position in reverse order. At each
step discard the first and last L occurrences of each state. This leaves
enough representatives on either side to make all the forward choices
distinct, even when state classes at different positions overlap.
-/
open Finset
namespace BDR.Sharp.Ordering

variable {σ : Type*} [DecidableEq σ] [Fintype σ]

def earlier (S : Finset ℕ) (f : ℕ → σ) (x : ℕ) :=
  S.filter fun y => f y = f x ∧ y < x

def later (S : Finset ℕ) (f : ℕ → σ) (x : ℕ) :=
  S.filter fun y => f y = f x ∧ x < y

def trim (L : ℕ) (f : ℕ → σ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun x => L ≤ (earlier S f x).card ∧ L ≤ (later S f x).card

theorem trim_loss (L : ℕ) (f : ℕ → σ) (S : Finset ℕ) :
    S.card ≤ (trim L f S).card + 2*L*Fintype.card σ := by
  let A := S.filter fun x => (earlier S f x).card < L
  let B := S.filter fun x => (later S f x).card < L
  have boundA : A.card ≤ L * Fintype.card σ := by
    rw [← card_univ]
    apply card_le_mul_card_image_of_maps_to (f := f) (fun _ _ => mem_univ _)
    intro a _
    let X := A.filter fun x => f x = a
    change X.card ≤ L
    rcases X.eq_empty_or_nonempty with e|ne
    · simp [e]
    let x := X.max' ne
    have mx : x ∈ X := X.max'_mem ne
    obtain ⟨hx,fx⟩ := mem_filter.mp mx
    have sub : X ⊆ insert x (earlier S f x) := by
      intro y hy
      obtain ⟨hy',fy⟩ := mem_filter.mp hy
      rcases (X.le_max' y hy).eq_or_lt with eq|lt
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert.mpr (.inr (mem_filter.mpr
        ⟨(mem_filter.mp hy').1,fy.trans fx.symm,lt⟩))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (mem_filter.mp hx).2)
  have boundB : B.card ≤ L * Fintype.card σ := by
    rw [← card_univ]
    apply card_le_mul_card_image_of_maps_to (f := f) (fun _ _ => mem_univ _)
    intro a _
    let X := B.filter fun x => f x = a
    change X.card ≤ L
    rcases X.eq_empty_or_nonempty with e|ne
    · simp [e]
    let x := X.min' ne
    have mx : x ∈ X := X.min'_mem ne
    obtain ⟨hx,fx⟩ := mem_filter.mp mx
    have sub : X ⊆ insert x (later S f x) := by
      intro y hy
      obtain ⟨hy',fy⟩ := mem_filter.mp hy
      rcases (X.min'_le y hy).eq_or_lt with eq|lt
      · exact mem_insert.mpr (.inl eq.symm)
      exact mem_insert.mpr (.inr (mem_filter.mpr
        ⟨(mem_filter.mp hy').1,fy.trans fx.symm,lt⟩))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (mem_filter.mp hx).2)
  have sub : S ⊆ trim L f S ∪ (A ∪ B) := by
    intro x hx
    simp only [trim,A,B,mem_union,mem_filter,hx,true_and]
    omega
  have := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le A B) _))
  rw [Nat.mul_assoc]
  omega

private def keep (L : ℕ) (tag : ℕ → ℕ → σ) (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => S
  | a+1 => trim L (tag (L-(a+1))) (keep L tag S a)

omit [Fintype σ] in
private lemma nested (L : ℕ) (tag : ℕ → ℕ → σ) (S : Finset ℕ) :
    Antitone (keep L tag S) :=
  antitone_nat_of_succ_le fun _ => filter_subset _ _

private lemma loss (L : ℕ) (tag : ℕ → ℕ → σ) (S : Finset ℕ) (a : ℕ) :
    S.card ≤ (keep L tag S a).card + a*(2*L*Fintype.card σ) := by
  induction a with
  | zero => simp [keep]
  | succ a ih =>
    have := trim_loss L (tag (L-(a+1))) (keep L tag S a)
    rw [keep,Nat.succ_mul]
    omega

def Link (par : ℕ → ℕ) (tag : ℕ → ℕ → σ) (before : ℕ → ℕ → Bool)
    (i : ℕ) (child parent : ℕ) : Prop :=
  tag i child = tag i parent ∧ (par i < i →
    if before i parent then child < parent else parent < child)

/-- Every edge gets the required orientation and every child passes
on its state. Roots use the convention that their parent is themselves. -/
theorem order {S : Finset ℕ} {L : ℕ} (tag : ℕ → ℕ → σ)
    (par : ℕ → ℕ) (before : ℕ → ℕ → Bool)
    (hp : ∀ i < L, par i ≤ i)
    (many : L*(2*L*Fintype.card σ) < S.card) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑(range L) ∧
      ∀ i < L, f i ∈ S ∧ Link par tag before i (f i) (f (par i)) := by
  let F := keep L tag S
  have haveRoot : (F L).Nonempty := card_pos.mp (by
    have e := loss L tag S L
    change 0 < (keep L tag S L).card
    omega)
  have mono : Antitone F := nested L tag S
  have build (k : ℕ) (hk : k ≤ L) : ∃ f : ℕ → ℕ, Set.InjOn f ↑(range k) ∧
      ∀ i < k, f i ∈ F (L-(i+1)) ∧ Link par tag before i (f i) (f (par i)) := by
    induction k with
    | zero => exact ⟨id,Function.injective_id.injOn,fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨f,inj,ok⟩ := ih (by omega)
      let A := F (L-(k+1))
      have choices : ∃ Q : Finset ℕ, L ≤ Q.card ∧
          ∀ y ∈ Q, y ∈ A ∧ (par k < k → Link par tag before k y (f (par k))) := by
        have aux (x) (hx : x ∈ F (L-k)) : x ∈ trim L (tag k) A := by
          have hsub : L-k = L-(k+1)+1 := by omega
          rw [hsub,show F (L-(k+1)+1) = trim L (tag (L-(L-(k+1)+1))) A from rfl,
            show L-(L-(k+1)+1) = k by omega] at hx
          exact hx
        by_cases root : par k < k
        · have x := aux _ (mono (show L-k ≤ L-(par k+1) by omega) (ok _ root).1)
          obtain ⟨_,left,right⟩ := mem_filter.mp x
          cases hb : before k (f (par k))
          · refine ⟨_,right,fun y hy => ?_⟩
            obtain ⟨mem,eq,lt⟩ := mem_filter.mp hy
            exact ⟨mem,fun _ => ⟨eq,fun _ => by simpa [hb] using lt⟩⟩
          · refine ⟨_,left,fun y hy => ?_⟩
            obtain ⟨mem,eq,lt⟩ := mem_filter.mp hy
            exact ⟨mem,fun _ => ⟨eq,fun _ => by simpa [hb] using lt⟩⟩
        · obtain ⟨x,hx⟩ := haveRoot
          have left := (mem_filter.mp (aux x (mono (Nat.sub_le L k) hx))).2.1
          exact ⟨_,left,fun _ hy => ⟨(mem_filter.mp hy).1,fun h => (root h).elim⟩⟩
      obtain ⟨Q,sz,qok⟩ := choices
      have used : ((range k).image f).card < Q.card :=
        card_image_le.trans_lt (by rw [card_range]; omega)
      obtain ⟨y,hy,fresh⟩ := exists_mem_notMem_of_card_lt_card used
      have diff (i) (hi : i < k) : f i ≠ y := fun e =>
        fresh (mem_image.mpr ⟨i,mem_range.mpr hi,e⟩)
      let g := fun i => if i = k then y else f i
      have lower (i) (hi : i < k) : g i = f i := if_neg hi.ne
      have upper : g k = y := if_pos rfl
      refine ⟨g,?_,?_⟩
      · intro i hi j hj e
        have hi := mem_range.mp hi
        have hj := mem_range.mp hj
        rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
        · by_contra ne
          have h := lt_of_le_of_ne (Nat.le_of_lt_succ hj) (Ne.symm ne)
          exact diff _ h ((lower _ h).symm.trans (e.symm.trans upper))
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|lt'
        · exact (diff _ lt ((lower _ lt).symm.trans (e.trans upper))).elim
        exact inj (mem_range.mpr lt) (mem_range.mpr lt')
          ((lower _ lt).symm.trans (e.trans (lower _ lt')))
      · intro i hi
        have p := hp i (by omega)
        rcases (Nat.le_of_lt_succ hi).eq_or_lt with eq|lt
        · subst i
          rw [upper]
          refine ⟨(qok _ hy).1,?_⟩
          rcases p.eq_or_lt with root|lt
          · rw [root,upper]
            exact ⟨rfl,fun h => (by omega : False).elim⟩
          rw [lower _ lt]
          exact (qok _ hy).2 lt
        rw [lower i lt,lower _ (p.trans_lt lt)]
        exact ok i lt
  obtain ⟨f,inj,ok⟩ := build L le_rfl
  exact ⟨f,inj,fun i hi => ⟨mono (Nat.zero_le _) (ok i hi).1,(ok i hi).2⟩⟩

end BDR.Sharp.Ordering
