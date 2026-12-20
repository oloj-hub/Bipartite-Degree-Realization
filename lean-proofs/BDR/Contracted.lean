import BDR.Certificate

/-!
# The contact graph on blocks

After grouping consecutive grades, two turns of one family can have identical
endpoints. Retain one representative of each such triple before splitting the
endpoints for the sweep. Tracks among the representatives are still tracks on
the block coordinates of the original turns.
-/

namespace BDR.Sharp
open Layout

variable {n m H q : ℕ} {T : ℕ → ℕ → ℤ} {t : Grade n} {b : Grade n → Grade m}

def blockX (b : Grade n → Grade m) (e : Turn n T t) := m - (b (Turn.high e)).val
def blockY (b : Grade n → Grade m) (e : Turn n T t) := (b (Turn.low e)).val

private theorem block_mono (hb : Monotone b) (a c : Turn n T t)
    (ht : Turn.tag a = Turn.tag c) (hx : blockX b a < blockX b c) :
    blockY b a ≤ blockY b c := by
  have hX : Turn.X a < Turn.X c := by
    have hh : Turn.high c < Turn.high a := by
      by_contra! h
      have := Fin.le_def.mp (hb h)
      unfold blockX at hx
      omega
    have := Fin.lt_def.mp hh
    have := (Turn.high a).isLt
    unfold Turn.X
    omega
  have hY : Turn.Y a ≤ Turn.Y c := by
    have ha := Turn.contact a
    have hc := Turn.contact c
    have hua : Turn.X a ≤ n := Nat.sub_le _ _
    have huc : Turn.X c ≤ n := Nat.sub_le _ _
    rw [ht] at ha
    cases he : Turn.tag c <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at ha hc <;>
      have := ha.comparable hc <;> omega
  exact Fin.le_def.mp (hb (Fin.le_def.mpr hY))

private theorem representatives {E : Type} [Fintype E] {X Y : E → ℕ} {tag : E → Bool}
    (mono : ∀ a c, tag a = tag c → X a < X c → Y a ≤ Y c) :
    ∃ (F : Type) (_ : Fintype F) (rep : F → E) (x y : F → ℕ),
      (∀ e, ∃ a, X (rep a) = X e ∧ Y (rep a) = Y e) ∧
      Ordered x y (tag ∘ rep) ∧ Coordinates x y (X ∘ rep) (Y ∘ rep) := by
  classical
  let key (e : E) := (X e, Y e, tag e)
  let F := ↥(Finset.univ.image key)
  have pre (a : F) : ∃ e, key e = a.val := by
    obtain ⟨e,_,he⟩ := Finset.mem_image.mp a.property
    exact ⟨e, he⟩
  choose rep spec using pre
  have inj : ∀ a c, (X ∘ rep) a = (X ∘ rep) c → (Y ∘ rep) a = (Y ∘ rep) c →
      (tag ∘ rep) a = (tag ∘ rep) c → a = c := by
    intro a c hx hy ht
    apply Subtype.ext
    rw [← spec a, ← spec c]
    exact Prod.ext hx (Prod.ext hy ht)
  obtain ⟨x,y,ord,coords⟩ := order_contacts inj (fun a c => mono (rep a) (rep c))
  refine ⟨F, inferInstance, rep, x, y, ?_, ord, coords⟩
  intro e
  let a : F := ⟨key e, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have he : key (rep a) = key e := spec a
  exact ⟨a, (Prod.mk.inj he).1, (Prod.mk.inj (Prod.mk.inj he).2).1⟩

private def restoreTracks {E F : Type} {X Y : E → ℕ} {tag : E → Bool} {rep : F → E}
    (A : Tracks (X ∘ rep) (Y ∘ rep) (tag ∘ rep) H q) : Tracks X Y tag H q where
  isX := A.isX
  lo := A.lo
  hi := A.hi
  contact i j := rep (A.contact i j)
  family := A.family
  alt := A.alt
  pos := A.pos
  endpoints := by
    intro i j hi hj
    obtain ⟨a,c,ha,hc⟩ := A.endpoints i j hi hj
    exact ⟨rep a, rep c, ha, hc⟩
  ordered := A.ordered
  later := A.later
  first := A.first
  second := A.second
  tags := A.tags

private theorem expanded_width_of_no_tracks {E : Type} [Fintype E]
    {x y X Y : E → ℕ} {tag : E → Bool}
    (ord : Ordered x y tag) (coords : Coordinates x y X Y)
    (hH : 2 ≤ H) (hq : 1 ≤ q) (noTracks : Tracks X Y tag H q → False) :
    ∃ r, HasPathwidthAtMost (expanded x y r) (90 * H * (q + 2)) := by
  obtain ⟨r,hr,dx,dy⟩ := ord.rows_dense
  obtain ⟨time,ht⟩ := hr.times ord
  refine ⟨r, ?_⟩
  rcases few_or_many r time H q with few | many
  · exact sweep hH hq ht.inj (expanded_local ord hr ht dx dy) few
  · exact (noTracks (extract_tracks ord hr ht coords many).some).elim

/-- The block path and all projected contacts admit a common decomposition.
The separator is projected too, so contacts incident with it cost one place. -/
theorem contracted_contact_width (hb : Monotone b) (onto : Function.Surjective b)
    (sep : ∀ i j : Grade n, GreedyContact n T i.val j.val → min i j ≤ t ∧ t ≤ max i j)
    (hH : 2 ≤ H)
    (noTracks : Tracks (blockX b) (blockY b) (@Turn.tag n T t) H (4 * (q+2)) → False) :
    ∃ G : SimpleGraph (Grade m), HasPathwidthAtMost G (100*H*(4*(q+2)+2)+1) ∧
      (∀ i j : Grade m, i.val + 1 = j.val → G.Adj i j) ∧
      ∀ i j : Grade n, GreedyContact n T i.val j.val → G.Adj (b j) (b i) ∨ b j = b i := by
  classical
  obtain ⟨F,hF,rep,x,y,cover,ord,coords⟩ := representatives (block_mono (t := t) (T := T) hb)
  letI := hF
  obtain ⟨r,hw⟩ := expanded_width_of_no_tracks ord coords hH (q := 4*(q+2))
    (by omega) (fun A => noTracks (restoreTracks A))
  let high (a : F) := b (Turn.high (rep a))
  let low (a : F) := b (Turn.low (rep a))
  have endsOf (e : Turn n T t) : ∃ a, high a = b (Turn.high e) ∧ low a = b (Turn.low e) := by
    obtain ⟨a,hx,hy⟩ := cover e
    refine ⟨a, Fin.ext ?_, Fin.ext hy⟩
    change m - (high a).val = m - (b (Turn.high e)).val at hx
    have ha := (high a).isLt
    have he := (b (Turn.high e)).isLt
    omega
  have mx (a c : F) (h : x a < x c) : high c ≤ high a := by
    have hx : m - (high a).val ≤ m - (high c).val := coords.monoX a c h
    have ha := (high a).isLt
    have hc := (high c).isLt
    apply Fin.le_def.mpr
    omega
  have my (a c : F) (h : y a < y c) : low a ≤ low c := Fin.le_def.mpr (coords.monoY a c h)
  have split (a : F) : low a ≤ b t ∧ b t ≤ high a := by
    have hs := sep _ _ (rep a).property.1
    exact ⟨hb hs.1, hb hs.2⟩
  have ends : ∃ a, high a = Fin.last m ∧ low a = 0 := by
    obtain ⟨e,he,le⟩ := Turn.ends (T := T) (t := t)
    obtain ⟨a,ha,la⟩ := endsOf e
    rw [he] at ha
    rw [le] at la
    obtain ⟨i,hi⟩ := onto (Fin.last m)
    obtain ⟨j,hj⟩ := onto 0
    refine ⟨a, ha.trans (le_antisymm (Fin.le_last _) ?_), la.trans (le_antisymm ?_ (Fin.zero_le _))⟩
    · exact hi.ge.trans (hb (Fin.le_last _))
    · exact (hb (Fin.zero_le j)).trans hj.le
  obtain ⟨G,hG,pub,keep⟩ := lift_width hw ord mx my split ends
  refine ⟨G, hG.weaken ?_, pub, ?_⟩
  · have h : 2 ≤ H * (4*(q+2)+2) := hH.trans (Nat.le_mul_of_pos_right _ (by omega))
    rw [Nat.mul_assoc, Nat.mul_assoc]
    omega
  intro i j hc
  rcases (sep i j hc).1.eq_or_lt with he | hlt
  · apply keep
    rcases min_choice i j with h | h
    · exact Or.inr (Or.inl (congrArg b (h.symm.trans he)))
    · exact Or.inl (congrArg b (h.symm.trans he))
  · let e : Turn n T t := ⟨(i,j),hc,Or.inl hlt⟩
    obtain ⟨a,ha,la⟩ := endsOf e
    change high a = b (max i j) at ha
    change low a = b (min i j) at la
    rcases le_total i j with h | h
    · rw [max_eq_right h] at ha
      rw [min_eq_left h] at la
      exact keep _ _ (Or.inr (Or.inr ⟨a,ha.symm,la.symm⟩))
    · rw [max_eq_left h] at ha
      rw [min_eq_right h] at la
      exact (keep _ _ (Or.inr (Or.inr ⟨a,ha.symm,la.symm⟩))).imp SimpleGraph.Adj.symm Eq.symm

end BDR.Sharp
