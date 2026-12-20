import BDR.Contracted

/-!
# Returning from blocks to individual grades

An interval of blocks determines an interval of positions on its path.
Use as endpoints the first and last positions of turns in that interval.
The endpoints still lie in the original boundary blocks, and both contacts
of an interior track lie between them.
-/

namespace BDR.Sharp
open Layout

variable {E : Type} {H r n m : ℕ} {T : ℕ → ℕ → ℤ} {t : Grade n}
  {b : Grade n → Grade m}

private theorem extremes [Fintype E] (x X : E → ℕ)
    (mono : ∀ a c, x a ≤ x c → X a ≤ X c)
    {l u : ℕ} (h : l ≤ u) (ends : ∃ a c, l = X a ∧ u = X c) :
    ∃ a c, X a = l ∧ X c = u ∧ x a ≤ x c ∧
      ∀ e, l ≤ X e → X e ≤ u → x a ≤ x e ∧ x e ≤ x c := by
  classical
  obtain ⟨f,g,rfl,rfl⟩ := ends
  let S := Finset.univ.filter fun a => X f ≤ X a ∧ X a ≤ X g
  have hf : f ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,h⟩
  have hg : g ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,le_rfl⟩
  obtain ⟨a,ha,first⟩ := S.exists_min_image x ⟨f,hf⟩
  obtain ⟨c,hc,last⟩ := S.exists_max_image x ⟨g,hg⟩
  refine ⟨a,c,le_antisymm (mono _ _ (first _ hf)) (Finset.mem_filter.mp ha).2.1,
    le_antisymm (Finset.mem_filter.mp hc).2.2 (mono _ _ (last _ hg)), first _ hc, ?_⟩
  intro e hl hu
  have he : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,hu⟩
  exact ⟨first _ he, last _ he⟩

private theorem expand [Fintype E] {x y X Y : E → ℕ} {tag : E → Bool}
    (mx : ∀ a c, x a ≤ x c → X a ≤ X c) (my : ∀ a c, y a ≤ y c → Y a ≤ Y c)
    (A : Tracks X Y tag H r) :
    ∃ W : Tracks x y tag H r, W.isX = A.isX ∧ W.family = A.family ∧ W.contact = A.contact ∧
      ∀ i j, i < H → j < r → ∃ a, W.lo i j = (if W.isX i then x a else y a) ∧
        A.lo i j = (if W.isX i then X a else Y a) := by
  classical
  let p (i : ℕ) (a : E) := if A.isX i then x a else y a
  let P (i : ℕ) (a : E) := if A.isX i then X a else Y a
  have mono (i : ℕ) (a c : E) : p i a ≤ p i c → P i a ≤ P i c := by
    cases hi : A.isX i
    · simpa [p,P,hi] using my a c
    · simpa [p,P,hi] using mx a c
  have ex (i j : ℕ) : ∃ a c, i < H → j < r →
      P i a = A.lo i j ∧ P i c = A.hi i j ∧ p i a ≤ p i c ∧
      ∀ e, A.lo i j ≤ P i e → P i e ≤ A.hi i j → p i a ≤ p i e ∧ p i e ≤ p i c := by
    by_cases h : i < H ∧ j < r
    · obtain ⟨a,c,hac⟩ := extremes (p i) (P i) (mono i) (A.pos i j h.1 h.2)
        (A.endpoints i j h.1 h.2)
      exact ⟨a,c,fun _ _ => hac⟩
    · exact ⟨A.contact i j,A.contact i j,fun hi hj => (h ⟨hi,hj⟩).elim⟩
  choose a c spec using ex
  have before (i l j k : ℕ) (hi : i < H) (hl : l < H) (same : A.isX i = A.isX l)
      (hj : j < r) (hk : k < r) (h : A.hi i j < A.lo l k) : p i (c i j) < p l (a l k) := by
    by_contra! h'
    rw [← (spec i j hi hj).2.1, ← (spec l k hl hk).1] at h
    have hp : p i (a l k) = p l (a l k) := by simp only [p,same]
    have hP : P i (a l k) = P l (a l k) := by simp only [P,same]
    exact h.not_ge (hP.ge.trans (mono i _ _ (hp.le.trans h')))
  let W : Tracks x y tag H r := {
    isX := A.isX
    lo := fun i j => p i (a i j)
    hi := fun i j => p i (c i j)
    contact := A.contact
    family := A.family
    alt := A.alt
    pos := fun i j hi hj => (spec i j hi hj).2.2.1
    endpoints := fun i j _ _ => ⟨a i j,c i j,rfl,rfl⟩
    ordered := fun i j k hi hjk hk => before i i j k hi hi rfl (hjk.trans hk) hk
      (A.ordered i j k hi hjk hk)
    later := fun i l j k hil hl same hj hk => before i l j k (hil.trans hl) hl same hj hk
      (A.later i l j k hil hl same hj hk)
    first := fun i j hi hj => (spec i j (by omega) hj).2.2.2 (A.contact i j)
      (A.first i j hi hj).1 (A.first i j hi hj).2
    second := fun i j hi hj => (spec (i+1) j hi hj).2.2.2 (A.contact i j)
      (A.second i j hi hj).1 (A.second i j hi hj).2
    tags := A.tags
  }
  exact ⟨W,rfl,rfl,rfl,fun i j hi hj => ⟨a i j, rfl, (spec i j hi hj).1.symm⟩⟩

/-- Lifting does not change the turn selected on any interface. The first
position of each lifted interval is in its first block in path order. -/
theorem expand_tracks (hb : Monotone b)
    (A : Tracks (blockX b) (blockY b) (@Turn.tag n T t) H r) :
    ∃ W : Tracks Turn.X Turn.Y (@Turn.tag n T t) H r,
      W.isX = A.isX ∧ W.family = A.family ∧ W.contact = A.contact ∧
      ∀ i j, i < H → j < r → ∃ z : Grade n,
        W.lo i j = (if W.isX i then n-z.val else z.val) ∧
        A.lo i j = (if W.isX i then m-(b z).val else (b z).val) := by
  classical
  have mx (a c : Turn n T t) (h : Turn.X a ≤ Turn.X c) : blockX b a ≤ blockX b c := by
    have hc := (Turn.high c).isLt
    unfold Turn.X at h
    have he : Turn.high c ≤ Turn.high a := Fin.le_def.mpr (by omega)
    exact Nat.sub_le_sub_left (Fin.le_def.mp (hb he)) _
  have my (a c : Turn n T t) (h : Turn.Y a ≤ Turn.Y c) : blockY b a ≤ blockY b c :=
    Fin.le_def.mp (hb (Fin.le_def.mpr h))
  obtain ⟨W,same,fam,contacts,lo⟩ := expand mx my A
  refine ⟨W,same,fam,contacts,?_⟩
  intro i j hi hj
  obtain ⟨a,h,h'⟩ := lo i j hi hj
  cases hx : W.isX i
  · exact ⟨Turn.low a, by simpa [hx,Turn.Y] using h, by simpa [hx,blockY] using h'⟩
  · exact ⟨Turn.high a, by simpa [hx,Turn.X] using h, by simpa [hx,blockX] using h'⟩

private theorem four_apart {X Y : E → ℕ} {tag : E → Bool}
    (A : Tracks X Y tag H r) {i j : ℕ} (hi : i < H) (hj : j+4 < r) :
    A.lo i j + 4 ≤ A.lo i (j+4) := by
  have step (k : ℕ) (hk : k+1 < r) : A.lo i k < A.lo i (k+1) :=
    (A.pos i k hi (by omega)).trans_lt (A.ordered i k (k+1) hi (by omega) hk)
  have h₁ := step j (by omega)
  have h₂ : A.lo i (j+1) < A.lo i (j+2) := step (j+1) (by omega)
  have h₃ : A.lo i (j+2) < A.lo i (j+3) := step (j+2) (by omega)
  have h₄ : A.lo i (j+3) < A.lo i (j+4) := step (j+3) hj
  omega

/-- Two adjacent blocks strictly inside a gap of four tracks can be
chosen away from the separating grade. Every grade of both blocks is
strictly between the marks, in path order. -/
theorem mark_gap {l u : Grade m → Grade n}
    (hb : Monotone b) (onto : Function.Surjective b)
    (sep : ∀ i j : Grade n, GreedyContact n T i.val j.val → min i j ≤ t ∧ t ≤ max i j)
    (fibers : ∀ i y, b y = i ↔ l i ≤ y ∧ y ≤ u i)
    (A : Tracks (blockX b) (blockY b) (@Turn.tag n T t) H r)
    (W : Tracks Turn.X Turn.Y (@Turn.tag n T t) H r)
    (lo : ∀ i j, i < H → j < r → ∃ z : Grade n,
      W.lo i j = (if W.isX i then n-z.val else z.val) ∧
      A.lo i j = (if W.isX i then m-(b z).val else (b z).val))
    (i j : ℕ) (hi : i < H) (hj : j+4 < r) :
    ∃ a c : Grade m, a.val+1 = c.val ∧ a ≠ b t ∧ c ≠ b t ∧
      ∀ y : Grade n, l a ≤ y → y ≤ u c →
        W.lo i j < (if W.isX i then n-y.val else y.val) ∧
        (if W.isX i then n-y.val else y.val) < W.lo i (j+4) := by
  have endpoints (v : Grade m) : b (l v) = v ∧ b (u v) = v := by
    obtain ⟨p,hp⟩ := onto v
    obtain ⟨hl,hu⟩ := (fibers v p).mp hp
    exact ⟨(fibers _ _).mpr ⟨le_rfl,hl.trans hu⟩, (fibers _ _).mpr ⟨hl.trans hu,le_rfl⟩⟩
  have blocks (p q : Grade n) (hd : (b p).val + 4 ≤ (b q).val)
      (side : b t ≤ b p ∨ b q ≤ b t) :
      ∃ a c : Grade m, a.val+1 = c.val ∧ a ≠ b t ∧ c ≠ b t ∧
        ∀ y : Grade n, l a ≤ y → y ≤ u c → p.val < y.val ∧ y.val < q.val := by
    have := (b q).isLt
    let a : Grade m := ⟨(b p).val+1, by omega⟩
    let c : Grade m := ⟨(b p).val+2, by omega⟩
    have ha : (b p).val < a.val := Nat.lt_succ_self _
    have hc : c.val < (b q).val := by change (b p).val+2 < (b q).val; omega
    have hac : a.val + 1 = c.val := rfl
    have hside : (b t).val ≤ (b p).val ∨ (b q).val ≤ (b t).val :=
      side.imp Fin.le_def.mp Fin.le_def.mp
    refine ⟨a,c,hac,fun he => ?_,fun he => ?_,?_⟩
    · have := congrArg Fin.val he
      omega
    · have := congrArg Fin.val he
      omega
    intro y hy hy'
    constructor
    · by_contra! h
      have := Fin.le_def.mp (((endpoints a).1.ge.trans (hb hy)).trans (hb (Fin.le_def.mpr h)))
      omega
    · by_contra! h
      have := Fin.le_def.mp (((hb (Fin.le_def.mpr h)).trans (hb hy')).trans (endpoints c).2.le)
      omega
  obtain ⟨z,hz,bz⟩ := lo i j hi (by omega)
  obtain ⟨w,hw,bw⟩ := lo i (j+4) hi hj
  have hd := four_apart A hi hj
  rw [bz,bw] at hd
  obtain ⟨e,_,he,_⟩ := W.endpoints i (j+4) hi hj
  have hs : Turn.low e ≤ t ∧ t ≤ Turn.high e := sep _ _ e.property.1
  have hw' := (Turn.high e).isLt
  have hw'' := w.isLt
  cases hx : W.isX i
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, Turn.Y] at hd hw hz he ⊢
    have hwt : w ≤ t := (Fin.le_def.mpr (show w.val ≤ (Turn.low e).val by omega)).trans hs.1
    obtain ⟨a,c,hac,ha,hc,between⟩ := blocks z w hd (.inr (hb hwt))
    exact ⟨a,c,hac,ha,hc,fun y hy hy' => by rw [hz,hw]; exact between y hy hy'⟩
  · simp only [hx, ↓reduceIte, Turn.X] at hd hw hz he ⊢
    have htw : t ≤ w := hs.2.trans (Fin.le_def.mpr (by omega))
    have hz' := (b z).isLt
    have hdiff : (b w).val + 4 ≤ (b z).val := by omega
    obtain ⟨a,c,hac,ha,hc,between⟩ := blocks w z hdiff (.inl (hb htw))
    refine ⟨a,c,hac,ha,hc,?_⟩
    intro y hy hy'
    have := between y hy hy'
    have := z.isLt
    omega

end BDR.Sharp
