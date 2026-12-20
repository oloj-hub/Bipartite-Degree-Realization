import BDR.GridTrajectories
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Sort

/-!
# Assigning lower visits to higher pairs

Choose one receiving pair for each lower visit. First group by the
integer height of that pair. Within each band use the growth from
the reference pair to the next pair, then the lower cost itself.
A common integer geometric progression suffices for all three groups.
-/

namespace BDR.Sharp.Trajectory
open Finset

variable {h row high site : ℕ → ℕ} {pair : ℕ → Finset ℕ}
  {S I : Finset ℕ} {D A E l r : ℕ}

/-- An integer progression with adjacent bands of relative width at
most five percent, including the singleton bands at small heights. -/
def scale : ℕ → ℕ
  | 0 => 1
  | i+1 => scale i + (scale i + 19)/20

private theorem scale_pos (i : ℕ) : i+1 ≤ scale i := by
  induction i with
  | zero => simp [scale]
  | succ i ih => rw [scale]; omega

private theorem scale_inc : StrictMono scale := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := scale_pos i
  rw [scale]
  omega

private theorem scale_growth {i j : ℕ} (h : i < j) : 101*scale i ≤ 100*scale j := by
  have := scale_inc.monotone (show i+1 ≤ j from h)
  rw [scale] at this
  omega

private theorem bracket (z : ℕ) (hz : 1 ≤ z) :
    ∃ i, scale i ≤ z ∧ 20*z ≤ 21*scale i := by
  let s := (range (z+1)).filter fun i => scale i ≤ z
  have ne : s.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega),hz⟩⟩
  let i := s.max' ne
  have hi : scale i ≤ z := (mem_filter.mp (s.max'_mem ne)).2
  have next : z < scale (i+1) := by
    by_contra! small
    have := scale_pos (i+1)
    have he : i+1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),small⟩
    exact (Nat.lt_succ_self i).not_ge (le_max' _ _ he)
  rw [scale] at next
  exact ⟨i,hi,by omega⟩

private theorem split_scale {P : Finset ℕ → ℕ → Prop} {z : ℕ → ℕ}
    (bound : ∀ i ∈ S, 1 ≤ z i ∧ z i ≤ D)
    (part : ∀ V ⊆ S, V.Nonempty → ∀ a, 1 ≤ a → a ≤ D →
      (∀ i ∈ V, a ≤ z i ∧ 20*z i ≤ 21*a) → P V a) :
    GeometricCover S D P := by
  let V := fun a => S.filter (fun i => a ≤ z i ∧ 20*z i ≤ 21*a)
  let ids := (range (D+1)).filter (fun i => (V (scale i)).Nonempty)
  refine ⟨ids,scale,fun i => V (scale i),?_,?_,fun _ _ _ _ lt => scale_growth lt⟩
  · intro j hj
    obtain ⟨p,cap⟩ := bound j hj
    obtain ⟨i,hi⟩ := bracket (z j) p
    have mem : j ∈ V (scale i) := mem_filter.mpr ⟨hj,hi⟩
    have := scale_pos i
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),⟨j,mem⟩⟩,mem⟩
  · intro i hi
    have ne := (mem_filter.mp hi).2
    obtain ⟨j,hj⟩ := ne
    obtain ⟨mem,hj',_⟩ := mem_filter.mp hj
    have cap := hj'.trans (bound j mem).2
    have pos : 1 ≤ scale i := by have := scale_pos i; omega
    have sub : V (scale i) ⊆ S := filter_subset _ _
    exact ⟨pos,cap,sub,part _ sub ⟨j,hj⟩ _ pos cap (fun _ h => (mem_filter.mp h).2)⟩

def siteCost (high : ℕ → ℕ) (i : ℕ) := 101 + (high (i+1) - high i)
def rise (high : ℕ → ℕ) (l i : ℕ) := high (i+1) - high (l+1)

/-- The lower visits in V have been assigned to sites strictly inside
a band of the upper trajectory. The two first lower pairs and the
four first and last upper pairs are excluded as in Lemma E. -/
structure Interior (h row high : ℕ → ℕ) (pair : ℕ → Finset ℕ)
    (S I V : Finset ℕ) (site : ℕ → ℕ) (l r : ℕ) : Prop where
  lower : V ⊆ S
  ends : l ∈ I ∧ r ∈ I
  width : 20*high r ≤ 21*high l
  assigned : ∀ j ∈ V, 2 ≤ j ∧ l+4 ≤ site j ∧ site j < r ∧
    site j ∈ I ∧ row j ∈ pair (site j)
  cheap : CheapGroup h V

/-- The two impossible configurations, stated in terms of their
consequence for the shorter middle quartile interval. -/
structure Exclusions (h row high : ℕ → ℕ) (pair : ℕ → Finset ℕ)
    (S I : Finset ℕ) : Prop where
  terminal : ∀ V site l r, Interior h row high pair S I V site l r →
    ∀ i ∈ V.image site, (∀ j ∈ V.image site, j ≤ i) → ShortWindow h V (siteCost high i)
  suffix : ∀ V site l r, Interior h row high pair S I V site l r →
    ∀ E i₀, 10000 ≤ E → l+4 ≤ i₀ → E ≤ rise high l i₀ →
    (∀ j ∈ V, i₀+3 ≤ site j ∧ 20*rise high l (site j) ≤ 21*E) →
    ∀ i ∈ V.image site, ShortWindow h V (siteCost high i)

private theorem group_price {V : Finset ℕ} (inc : StrictMono high)
    (bounds : ∀ i ∈ V, l+4 ≤ i ∧ 20*rise high l i ≤ 21*E) :
    ∑ i ∈ V, siteCost high i ≤ 113*E := by
  let f (i) := high (i+1)
  have mono : Monotone f := fun _ _ h => inc.monotone (Nat.add_le_add_right h 1)
  have cap (i) (hi : i ∈ V) : f i ≤ high (l+1) + (21*E)/20 := by
    have h := (bounds i hi).2
    unfold rise at h
    unfold f
    omega
  have cost (i) (hi : i ∈ V) : siteCost high i ≤ 102 * charge f (high (l+1)) i := by
    have hl := (bounds i hi).1
    have := inc.monotone (show l+1 ≤ i by omega)
    have := inc (show i < i+1 by omega)
    unfold siteCost charge f
    rw [show i-1+1 = i by omega]
    omega
  have total := sum_le_sum cost
  rw [← mul_sum] at total
  have := charge_bound (L := high (l+1)) mono cap
  omega

private theorem cost_cover {V : Finset ℕ} (inc : StrictMono high)
    (lower : ∀ j ∈ V, 2 ≤ j ∧ l+4 ≤ site j ∧ site j < r)
    (upper : ∀ j ∈ V, cost h j ≤ A.sqrt ∧
      rise high l (site j) < 2*(cost h j*cost h j))
    (last : ∀ W ⊆ V, CheapGroup h W → ∀ i ∈ W.image site,
      (∀ j ∈ W.image site, j ≤ i) → ShortWindow h W (siteCost high i)) :
    GeometricCover V A (fun W a =>
      ∃ k : ℕ, k*k = a ∧ (∀ j ∈ W, k ≤ cost h j ∧ cost h j < 2*k) ∧
        (CheapGroup h W → ShortWindow h W (110*a))) := by
  have base : GeometricCover V A.sqrt (fun W k =>
      ∀ j ∈ W, k ≤ cost h j ∧ cost h j < 2*k) := by
    apply split_scale (z := cost h)
    · exact fun j hj => ⟨by unfold cost; omega,(upper j hj).1⟩
    intro W _ _ k hk _ bounds j hj
    have := bounds j hj
    omega
  obtain ⟨I,w,F,cover,data,growth⟩ := base
  refine ⟨I,fun i => w i*w i,F,cover,?_,?_⟩
  · intro i hi
    obtain ⟨p,bnd,sub,b⟩ := data i hi
    refine ⟨Nat.mul_le_mul p p,Nat.le_sqrt.mp bnd,sub,w i,rfl,b,?_⟩
    intro cheap
    have ne : ((F i).image site).Nonempty :=
      (card_pos.mp (show 0 < (F i).card by have := cheap.1; omega)).image _
    let z := ((F i).image site).max' ne
    have hz : z ∈ (F i).image site := max'_mem _ _
    have test := last _ sub cheap z hz (fun j hj => le_max' _ _ hj)
    have small : siteCost high z ≤ 110*(w i*w i) := by
      obtain ⟨j,hj,he⟩ := mem_image.mp hz
      rw [← he]
      have b₁ := (lower j (sub hj)).2.1
      have b₂ := inc.monotone (show l+1 ≤ site j by omega)
      have b₃ := (upper j (sub hj)).2
      have b₄ := (b j hj).2.le
      have b₅ := Nat.mul_le_mul b₄ b₄
      rw [Nat.mul_mul_mul_comm 2 _ 2 _] at b₅
      have b₆ := Nat.mul_le_mul p p
      unfold siteCost
      unfold rise at b₃
      omega
    obtain ⟨U,L,R,s,m,g,c⟩ := test
    exact ⟨U,L,R,s,m,g,by dsimp; omega⟩
  · intro i hi j hj lt
    have gr := growth i hi j hj lt
    have := Nat.mul_le_mul gr (show w i ≤ w j by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc] at this
    exact this

private theorem site_cover {V : Finset ℕ} (inc : StrictMono high)
    (ex : Exclusions h row high pair S I)
    (interior : ∀ W ⊆ V, CheapGroup h W → Interior h row high pair S I W site l r)
    (lower : ∀ j ∈ V, l+4 ≤ site j)
    (band : ∀ j ∈ V, 2*(cost h j*cost h j) ≤ rise high l (site j) ∧
      rise high l (site j) ≤ A) :
    GeometricCover V A (fun U E =>
      (∀ j ∈ U, cost h j ≤ E.sqrt) ∧
      (∑ i ∈ U.image site, siteCost high i) ≤ 113*E ∧
      ∃ (J : Finset ℕ) (F : ℕ → Finset ℕ), J.card ≤ 4 ∧ U ⊆ J.biUnion F ∧
        ∀ i ∈ J, F i ⊆ U ∧ (CheapGroup h (F i) → ∀ j ∈ (F i).image site,
          ShortWindow h (F i) (siteCost high j))) := by
  apply split_scale (z := fun j => rise high l (site j))
  · intro j hj
    have := inc (show l+1 < site j+1 by have := lower _ hj; omega)
    exact ⟨by unfold rise; omega,(band j hj).2⟩
  intro U hu ne E _ _ bounds
  have small (j) (hj : j ∈ U) : cost h j ≤ E.sqrt := by
    have := (band j (hu hj)).1
    have := (bounds j hj).2
    exact Nat.le_sqrt.mpr (by omega)
  have price (i) (hi : i ∈ U.image site) : l+4 ≤ i ∧ 20*rise high l i ≤ 21*E := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨lower _ (hu hj),(bounds j hj).2⟩
  let i₀ := (U.image site).min' (ne.image site)
  have fi : i₀ ∈ U.image site := min'_mem _ _
  have base : E ≤ rise high l i₀ := by
    obtain ⟨j,hj,he⟩ := mem_image.mp fi
    rw [← he]
    exact (bounds j hj).1
  let group (j : ℕ) := min 3 (site j-i₀)
  let F (i : ℕ) := U.filter fun j => group j = i
  refine ⟨small,group_price inc price,range 4,F,by simp,?_,?_⟩
  · intro j hj
    exact mem_biUnion.mpr ⟨group j,mem_range.mpr (by unfold group; omega),mem_filter.mpr ⟨hj,rfl⟩⟩
  intro i hi
  have sub : F i ⊆ U := filter_subset _ _
  refine ⟨sub,?_⟩
  intro cheap k hk
  have inside := interior (F i) (sub.trans hu) cheap
  by_cases early : i < 3
  · have unique (a) (ha : a ∈ (F i).image site) : a = i₀+i := by
      have h₁ : i₀ ≤ a := min'_le _ _ (image_mono site sub ha)
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      have h₂ := (mem_filter.mp hj).2
      unfold group at h₂
      omega
    exact ex.terminal _ _ _ _ inside k hk
      (fun j hj => le_of_eq ((unique j hj).trans (unique k hk).symm))
  · have least : 10000 ≤ E := by
      obtain ⟨j,hj⟩ := ne
      have big := Nat.le_sqrt.mp (small j hj)
      have := Nat.mul_le_mul (show 101 ≤ cost h j by unfold cost; omega)
        (show 101 ≤ cost h j by unfold cost; omega)
      omega
    apply ex.suffix _ _ _ _ inside E i₀ least (price _ fi).1 base _ k hk
    intro j hj
    have h₂ := (mem_filter.mp hj).2
    unfold group at h₂
    exact ⟨by omega,(bounds j (sub hj)).2⟩

/-- Choose a receiving pair for every low visit, and split the
assignments into the three geometric covers used in Lemma E. -/
theorem bands_of_exclusions (inc : StrictMono high)
    (maxHi : ∀ i ∈ I, high i ≤ D) (gap : ∀ j ∈ S, ∀ i ∈ I, h j < high i)
    (two : ∀ i, (pair i).card ≤ 2)
    (hit : ∀ j ∈ S, ∃ i ∈ I, row j ∈ pair i)
    (single : ∀ V ⊆ S, ∀ i, LateCost h (V.filter (fun j => row j = i)))
    (ex : Exclusions h row high pair S I) : Bands h row S D := by
  classical
  have assigned (j : ℕ) : ∃ i, j ∈ S → i ∈ I ∧ row j ∈ pair i := by
    by_cases hj : j ∈ S
    · obtain ⟨i,hi,loc⟩ := hit j hj
      exact ⟨i,fun _ => ⟨hi,loc⟩⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose site spec using assigned
  apply split_scale (z := fun j => high (site j))
  · intro j hj
    have hsite := (spec j hj).1
    have := gap j hj _ hsite
    exact ⟨by omega,maxHi _ hsite⟩
  intro V sub ne A _ _ bounds
  obtain ⟨a,ha,first⟩ := V.exists_min_image site ne
  obtain ⟨b,hb,last⟩ := V.exists_max_image site ne
  let l := site a
  let r := site b
  have lo : A ≤ high l := (bounds a ha).1
  have hi : 20*high r ≤ 21*A := (bounds b hb).2
  let omitted := V.filter fun j => site j < l+4 ∨ site j = r
  have om : (omitted.image site).card ≤ 5 := by
    have sub' : omitted.image site ⊆ insert r (Ico l (l+4)) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      exact mem_insert.mpr (he.symm.imp_right (fun lt => mem_Ico.mpr ⟨first _ hj,lt⟩))
    have := (card_le_card sub').trans (card_insert_le _ _)
    rw [Nat.card_Ico] at this
    omega
  let core := V.filter (fun j => 2 ≤ j ∧ l+4 ≤ site j ∧ site j < r ∧ cost h j ≤ A.sqrt)
  let small := core.filter (fun j => 2*(cost h j*cost h j) ≤ rise high l (site j))
  let large := core.filter (fun j => rise high l (site j) < 2*(cost h j*cost h j))
  have coreIn : core ⊆ V := filter_subset _ _
  have smallIn : small ⊆ core := filter_subset _ _
  have largeIn : large ⊆ core := filter_subset _ _
  have inner (W) (hw : W ⊆ core) (cheap : CheapGroup h W) :
      Interior h row high pair S I W site l r := by
    refine ⟨hw.trans (coreIn.trans sub),⟨(spec _ (sub ha)).1,(spec _ (sub hb)).1⟩,by omega,?_,cheap⟩
    intro j hj
    obtain ⟨hv,hj,hl,hr,_⟩ := mem_filter.mp (hw hj)
    exact ⟨hj,hl,hr,spec j (sub hv)⟩
  refine ⟨{
    site := site
    pair := pair
    c := siteCost high
    loc := fun j hj => (spec _ (sub hj)).2
    two := two
    height := ?_
    single := fun W hw => single _ (hw.trans sub)
    omitLow := range 2
    omitHigh := omitted
    lowSize := by simp
    highSub := filter_subset _ _
    highSize := om
    small := small
    large := large
    cover := ?_
    smallSub := smallIn.trans coreIn
    siteGroups := ?_
    costGroups := ?_
  }⟩
  · intro j hj
    have := gap _ (sub hj) _ (spec a (sub ha)).1
    have := (bounds a ha).2
    omega
  · intro j hj
    by_cases early : j < 2
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_range.mpr early))))
    by_cases skipSite : site j < l+4 ∨ site j = r
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨hj,skipSite⟩))))
    by_cases highCost : A.sqrt < cost h j
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,highCost⟩)))
    have last' : site j ≤ r := last _ hj
    have hc : j ∈ core := mem_filter.mpr ⟨hj,by omega⟩
    rcases le_or_gt (2*(cost h j*cost h j)) (rise high l (site j)) with le|lt
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hc,le⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hc,lt⟩)
  · apply site_cover inc ex (fun W hw => inner _ (hw.trans smallIn))
    · exact fun j hj => (mem_filter.mp (smallIn hj)).2.2.1
    intro j hj
    have hcap := inc.monotone (show site j+1 ≤ r from (mem_filter.mp (smallIn hj)).2.2.2.1)
    have hbase := inc.monotone (show l ≤ l+1 by omega)
    exact ⟨(mem_filter.mp hj).2,by unfold rise; omega⟩
  · apply cost_cover (site := site) (l := l) (r := r) inc
    · intro j hj
      obtain ⟨_,h₁,h₂,h₃,_⟩ := mem_filter.mp (largeIn hj)
      exact ⟨h₁,h₂,h₃⟩
    · exact fun j hj => ⟨(mem_filter.mp (largeIn hj)).2.2.2.2,(mem_filter.mp hj).2⟩
    · exact fun W hw cheap => ex.terminal _ _ _ _ (inner W (hw.trans largeIn) cheap)

/-! ## The two high-path configurations -/

/-- Quartile positions use the one-based ranks of the paper. -/
structure Quartiles (V : Finset ℕ) where
  a : Fin V.card
  b : Fin V.card
  c : Fin V.card
  first : a.val+1 = V.card/4
  middle : b.val+1 = V.card/2
  last : c.val+1 = 3*V.card/4

variable {V : Finset ℕ}

def quartiles (many : 1000000000000 ≤ V.card) : Quartiles V where
  a := ⟨V.card/4-1,by omega⟩
  b := ⟨V.card/2-1,by omega⟩
  c := ⟨3*V.card/4-1,by omega⟩
  first := by dsimp; omega
  middle := by dsimp; omega
  last := by dsimp; omega

def atRank (V : Finset ℕ) (i : Fin V.card) := V.orderEmbOfFin rfl i

theorem atRank_mem (V : Finset ℕ) (i : Fin V.card) : atRank V i ∈ V :=
  V.orderEmbOfFin_mem rfl i

theorem atRank_strict (V : Finset ℕ) : StrictMono (atRank V) :=
  (V.orderEmbOfFin rfl).strictMono

def Quartiles.gap (Q : Quartiles V) (h : ℕ → ℕ) :=
  min (h (atRank V Q.b) - h (atRank V Q.a)) (h (atRank V Q.c) - h (atRank V Q.b))

private theorem short_of_gap {K : ℕ} (inc : StrictMono h) (many : 1000000000000 ≤ V.card)
    (Q : Quartiles V) (gap : Q.gap h ≤ 10000000*K) : ShortWindow h V K := by
  have interval (a b : Fin V.card) (len : V.card ≤ 5*(b.val+1-a.val))
      (span : h (atRank V b) - h (atRank V a) ≤ 10000000*K) : ShortWindow h V K := by
    refine ⟨(Icc a b).image (atRank V),h (atRank V a),h (atRank V b),?_,?_,?_,by omega⟩
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact atRank_mem _ _
    · rw [card_image_of_injective _ (atRank_strict V).injective, Fin.card_Icc]
      exact len
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨ha,hb⟩ := mem_Icc.mp hi
      have mono := (inc.comp (atRank_strict V)).monotone
      exact ⟨mono ha,mono hb⟩
  have ha := Q.first
  have hb := Q.middle
  have hc := Q.last
  unfold Quartiles.gap at gap
  rcases min_le_iff.mp gap with left|right
  · exact interval Q.a Q.b (by omega) left
  · exact interval Q.b Q.c (by omega) right

/-- A suffix test begins after the first three sites, including
unoccupied sites. In the terminal test the distinguished site is last. -/
def Distinguished (high site : ℕ → ℕ) (V : Finset ℕ) (l i : ℕ) : Prop :=
  (∀ j ∈ V.image site, j ≤ i) ∨
  ∃ E i₀, 10000 ≤ E ∧ l+4 ≤ i₀ ∧ E ≤ rise high l i₀ ∧
    ∀ j ∈ V, i₀+3 ≤ site j ∧ 20*rise high l (site j) ≤ 21*E

/-- Both impossible configurations use the same three quartiles on
the lower path. Their only difference is the distinguished site. -/
structure HighConfig (h row high : ℕ → ℕ) (pair : ℕ → Finset ℕ)
    (S I : Finset ℕ) where
  V : Finset ℕ
  site : ℕ → ℕ
  l : ℕ
  r : ℕ
  i : ℕ
  Q : Quartiles V
  data : Interior h row high pair S I V site l r
  occupied : i ∈ V.image site
  chosen : Distinguished high site V l i
  cheap : 10000000 * siteCost high i < Q.gap h

/-- Excluding the configurations implies the short-interval tests
required for the counting proof. -/
theorem exclusions_of_no_config (inc : StrictMono h)
    (no : ¬ Nonempty (HighConfig h row high pair S I)) :
    Exclusions h row high pair S I := by
  have test (V site l r) (data : Interior h row high pair S I V site l r)
      (i) (hi : i ∈ V.image site) (sel : Distinguished high site V l i) :
      ShortWindow h V (siteCost high i) := by
    let Q := quartiles data.cheap.1
    apply short_of_gap inc data.cheap.1 Q
    by_contra! gap
    exact no ⟨⟨V,site,l,r,i,Q,data,hi,sel,gap⟩⟩
  constructor
  · intro V site l r data i hi last
    exact test _ _ _ _ data i hi (.inl last)
  · intro V site l r data E i₀ big left base rest i hi
    exact test _ _ _ _ data i hi (.inr ⟨E,i₀,big,left,base,rest⟩)

end BDR.Sharp.Trajectory
