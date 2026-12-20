import BDR.GridScales
import BDR.GridLevels
import BDR.GridRanks

/-!
# Primary swaps and both signs of corrections

At a good level four separated children supply tokens of both types.
The two middle children give a large dyadic bin of positive gains.
The two outer children realize either sign, with every magnitude at
least as large as any of the inner gains.
-/

open Finset
namespace BDR.Sharp

/-- Select a frequent dyadic bin, rounding its count down to a power
of two. All counts and bounds use integer inequalities. -/
theorem primary_bin {n m P : ℕ} (d : Fin m → ℕ) (hm : 0 < m)
    (bounds : ∀ t, 0 < d t ∧ d t ≤ n ∧ d t ≤ P)
    (power : ∃ p : ℕ, 2^p = P) :
    ∃ U N, (∃ e ≤ Nat.clog 2 n, 2^e = U) ∧ (∃ e : ℕ, 2^e = N) ∧
      0 < N ∧ U ≤ P ∧ m ≤ 2 * (Nat.clog 2 n + 1) * N ∧
      ∃ f : Fin N ↪ Fin m, ∀ t, U < 2*d (f t) ∧ d (f t) ≤ U := by
  let L := Nat.clog 2 n + 1
  have hp : 0 < L := Nat.succ_pos _
  let bin (t : Fin m) : Fin L :=
    ⟨Nat.clog 2 (d t), Nat.lt_succ_of_le (Nat.clog_mono_right _ (bounds t).2.1)⟩
  have small : L * ((m-1)/L) < m := lt_of_le_of_lt (Nat.mul_div_le _ _) (by omega)
  obtain ⟨e,he⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card bin
    (n := (m-1)/L) (by simpa only [Fintype.card_fin] using small)
  let S := univ.filter fun t => bin t = e
  have hs : (m-1)/L < S.card := he
  have hm' : m ≤ L * S.card := by
    have := (Nat.div_lt_iff_lt_mul hp).mp hs
    rw [Nat.mul_comm]
    omega
  let N := 2 ^ Nat.log 2 S.card
  have size : N ≤ S.card := Nat.pow_log_le_self _ (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hs))
  have pos : 0 < N := Nat.pow_pos (by decide)
  have frequent : m ≤ 2 * L * N := by
    have hu : S.card < 2 ^ (Nat.log 2 S.card + 1) :=
      Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _)
    rw [Nat.pow_succ] at hu
    exact hm'.trans ((Nat.mul_le_mul_left _ hu.le).trans (le_of_eq (by unfold N; ring)))
  let f : Fin N ↪ Fin m :=
    ((Fin.castLEOrderEmb size).trans (S.orderEmbOfFin rfl)).toEmbedding
  have bin_eq (t : Fin N) : Nat.clog 2 (d (f t)) = e.val := by
    have mem : f t ∈ S := S.orderEmbOfFin_mem rfl (Fin.castLE size t)
    exact congrArg Fin.val (mem_filter.mp mem).2
  refine ⟨2^e.val, N, ⟨e.val, Nat.le_of_lt_succ e.isLt, rfl⟩, ⟨_,rfl⟩, pos,
    ?_, frequent, f, ?_⟩
  · obtain ⟨p,rfl⟩ := power
    rw [← bin_eq ⟨0,pos⟩]
    exact Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow (bounds _).2.2)
  · intro t
    have eq := bin_eq t
    refine ⟨?_, eq ▸ Nat.le_pow_clog (by decide : 1 < 2) (d (f t))⟩
    rcases h : e.val with _ | k
    · have := (bounds (f t)).1
      simp only [pow_zero]
      omega
    · have hlt : 2^k < d (f t) := Nat.pow_lt_of_lt_clog (by rw [eq,h]; omega)
      rw [Nat.pow_succ]
      omega

namespace MarkedGrid
variable {n H q i a b N lo hi U Z P T t : ℕ}

/-- Each swap uses one up token x and one down token y. The two signs
refer to the order of the positions. Each magnitude lies in (lo/2,hi]. -/
def Swaps (G : MarkedGrid n H q) (i a b N lo hi : ℕ) (positive : Bool) : Prop :=
  ∃ x y : Fin N ↪ ℕ, ∀ j, x j ∈ G.up i ∧ y j ∈ G.down i ∧
    let l := G.pos i (if positive then x j else y j)
    let r := G.pos i (if positive then y j else x j)
    G.mark i a ≤ l ∧ r ≤ G.mark i b ∧ lo < 2 * (r-l) ∧ r-l ≤ hi

def Primary (G : MarkedGrid n H q) (i a b U N : ℕ) : Prop :=
  G.Swaps i a b N U U true

/-- The primary and the two signs of correction are alternatives.
No simultaneous disjointness across alternatives is required. -/
def Offers (G : MarkedGrid n H q) (i a b P Z : ℕ) : Prop :=
  ∃ U N, (∃ e ≤ Nat.clog 2 n, 2^e = U) ∧ (∃ e : ℕ, 2^e = N) ∧
    0 < N ∧ U ≤ P ∧ Z ≤ 4 * (Nat.clog 2 n + 1) * N ∧
    G.Primary i a b U N ∧
    ∀ sign, G.Swaps i a b ((Z+1)/2) U P sign

variable {G : MarkedGrid n H q}

theorem Swaps.extend {u v : ℕ} {sign : Bool} (h : G.Swaps i u v N lo hi sign)
    (hi' : i < H) (hau : a ≤ u) (hu : u < q) (hvb : v ≤ b) (hb : b < q) :
    G.Swaps i a b N lo hi sign := by
  obtain ⟨x,y,hxy⟩ := h
  refine ⟨x,y,fun j => ?_⟩
  obtain ⟨hx, hy, hl, hr, rest⟩ := hxy j
  exact ⟨hx,hy,(G.mark_mono hi' hau hu).trans hl, hr.trans (G.mark_mono hi' hvb hb), rest⟩

theorem Swaps.trim {M : ℕ} {sign : Bool} (h : G.Swaps i a b N lo hi sign)
    (hm : M ≤ N) : G.Swaps i a b M lo hi sign := by
  obtain ⟨x,y,hxy⟩ := h
  let f := (Fin.castLEOrderEmb hm).toEmbedding
  exact ⟨f.trans x,f.trans y,fun j => hxy (f j)⟩

/-- Supply on a single interval, with multiplicity counted by token identities. -/
def Tokens (G : MarkedGrid n H q) (i a b N : ℕ) (V : Finset ℕ) : Prop :=
  ∃ x : Fin N ↪ ℕ, ∀ j, x j ∈ V ∧ G.mark i a ≤ G.pos i (x j) ∧ G.pos i (x j) ≤ G.mark i b

theorem tokens_of_bound (G : MarkedGrid n H q) (i a b N : ℕ) (V : Finset ℕ)
    (bound : N ≤ (V.filter fun v => G.mark i a ≤ G.pos i v ∧ G.pos i v ≤ G.mark i b).card) :
    G.Tokens i a b N V := by
  let S := V.filter fun v => G.mark i a ≤ G.pos i v ∧ G.pos i v ≤ G.mark i b
  let f := ((Fin.castLEOrderEmb bound).trans (S.orderEmbOfFin rfl)).toEmbedding
  exact ⟨f,fun j => mem_filter.mp (S.orderEmbOfFin_mem rfl (Fin.castLE bound j))⟩

/-- The two inner groups give the primary bin. Every outer swap
spans every inner swap, so its magnitude exceeds half the bin width. -/
theorem four_swaps (G : MarkedGrid n H q) (hi' : i < H) (hb : b < q)
    (L R : Fin 4 → ℕ)
    (inside : ∀ j, a ≤ L j ∧ L j ≤ R j ∧ R j ≤ b)
    (sep : ∀ j k, j < k → R j < L k)
    (hz : 0 < Z) (power : ∃ p : ℕ, 2^p = P)
    (width : G.mark i b - G.mark i a ≤ P)
    (up : ∀ j, G.Tokens i (L j) (R j) ((Z+1)/2) (G.up i))
    (down : ∀ j, G.Tokens i (L j) (R j) ((Z+1)/2) (G.down i)) :
    G.Offers i a b P Z := by
  unfold Tokens at up down
  choose x hx using up
  choose y hy using down
  let m := (Z+1)/2
  let d (t : Fin m) := G.pos i (y 2 t) - G.pos i (x 1 t)
  have lo' (j) : G.mark i a ≤ G.mark i (L j) :=
    G.mark_mono hi' (inside j).1 ((inside j).2.1.trans_lt ((inside j).2.2.trans_lt hb))
  have hi'' (j) : G.mark i (R j) ≤ G.mark i b :=
    G.mark_mono hi' (inside j).2.2 hb
  have inc (j k) (h : j < k) : G.mark i (R j) < G.mark i (L k) :=
    G.strict _ _ _ hi' (sep j k h) ((inside k).2.1.trans_lt ((inside k).2.2.trans_lt hb))
  have inner (t : Fin m) :
      G.mark i a ≤ G.pos i (x 1 t) ∧ G.pos i (x 1 t) < G.pos i (y 2 t) ∧
      G.pos i (y 2 t) ≤ G.mark i b :=
    ⟨(lo' _).trans (hx 1 t).2.1,
      (hx 1 t).2.2.trans_lt ((inc 1 2 (by decide)).trans_le (hy 2 t).2.1),
      (hy 2 t).2.2.trans (hi'' _)⟩
  have bounds (t : Fin m) : 0 < d t ∧ d t ≤ n ∧ d t ≤ P := by
    have := inner t
    have := G.mark_le i b hi' hb
    unfold d
    omega
  obtain ⟨U,N,hu,hn,hp,le,count,f,hf⟩ :=
    primary_bin d (by unfold m; omega) bounds power
  refine ⟨U,N,hu,hn,hp,le,?_,?_,?_⟩
  · rw [show 4 * (Nat.clog 2 n + 1) * N = 2 * (2 * (Nat.clog 2 n + 1) * N) by ring]
    unfold m at count
    omega
  · exact ⟨f.trans (x 1), f.trans (y 2), fun j =>
      ⟨(hx 1 _).1,(hy 2 _).1,(inner _).1,(inner _).2.2,hf j⟩⟩
  · have outer (s t : ℕ) (hs : G.mark i (L 0) ≤ s ∧ s ≤ G.mark i (R 0))
        (ht : G.mark i (L 3) ≤ t ∧ t ≤ G.mark i (R 3)) :
        G.mark i a ≤ s ∧ t ≤ G.mark i b ∧ U < 2 * (t-s) ∧ t-s ≤ P := by
      let j := f ⟨0,hp⟩
      have h₁ := hs.2.trans_lt ((inc 0 1 (by decide)).trans_le (hx 1 j).2.1)
      have h₂ := (hy 2 j).2.2.trans_lt ((inc 2 3 (by decide)).trans_le ht.1)
      have := (lo' 0).trans hs.1
      have := ht.2.trans (hi'' 3)
      have h : U < 2 * (G.pos i (y 2 j) - G.pos i (x 1 j)) := (hf ⟨0,hp⟩).1
      omega
    intro sign
    cases sign with
    | false => exact ⟨x 3,y 0,fun j =>
        ⟨(hx 3 j).1,(hy 0 j).1,outer _ _ (hy 0 j).2 (hx 3 j).2⟩⟩
    | true => exact ⟨x 0,y 3,fun j =>
        ⟨(hx 0 j).1,(hy 3 j).1,outer _ _ (hx 0 j).2 (hy 3 j).2⟩⟩

/-- Stock pointing from row i towards its neighbor h. -/
def stock (G : MarkedGrid n H q) (i h : ℕ) : Finset ℕ :=
  if h < i then G.up i else G.down i

theorem neighbor_tokens (G : MarkedGrid n H q) {h : ℕ}
    (hi' : i < H) (hh : h < H) (adj : h+1 = i ∨ i+1 = h)
    (ha : 0 < a) (hab : a < b) (hb : b+1 < q)
    (score : Z ≤ G.reversibleScale h a b (repetitionCount T)) :
    G.Tokens i (a-1) (b+1) ((Z+1)/2) (G.stock i h) := by
  have le := score.trans (G.reversibleScale_upper hh (by omega) (repetitionCount_pos T) _)
  have many : (Z+1)/2 ≤ G.mark h b - G.mark h a := by omega
  rcases adj with e|e
  · subst i
    rw [stock, if_pos (Nat.lt_succ_self h)]
    exact G.tokens_of_bound _ _ _ _ _ (many.trans (G.supply h a b hi' ha hab hb).2)
  · subst h
    rw [stock, if_neg (Nat.not_lt_of_le (Nat.le_succ i))]
    exact G.tokens_of_bound _ _ _ _ _ (many.trans (G.supply i a b hh ha hab hb).1)

noncomputable def childScore (G : MarkedGrid n H q) (T : ℕ) (I : ColInterval)
    (i : ℕ) (j : Fin (2^200)) : ℕ :=
  G.reversibleScale i (I.child j.val).left (I.child j.val).right (repetitionCount T)

theorem child_tokens (G : MarkedGrid n H q) {I : ColInterval} {h : ℕ}
    (ht : 4 ≤ T) (hi' : i < H) (hh : h < H) (adj : h+1 = i ∨ i+1 = h)
    (hb : I.right < q) (len : I.gaps = levelGaps T (t+1))
    (j : Fin (2^200)) (score : Z ≤ G.childScore T I h j) :
    G.Tokens i ((I.child j.val).left-1) ((I.child j.val).right+1)
      ((Z+1)/2) (G.stock i h) := by
  have := ColInterval.child_middle ht len j.isLt
  have hlen := ColInterval.child_gaps len j.val
  have := levelGaps_lower ht t
  unfold ColInterval.gaps at hlen
  exact G.neighbor_tokens hi' hh adj (by omega) (by omega) (by omega) score

private theorem mid_bounds (G : MarkedGrid n H q) {I : ColInterval}
    (ht : 16 ≤ T) (hn : Nat.log 2 n + 1 ≤ T^3) (hi' : i < H)
    (hb : I.right < q) (len : I.gaps = levelGaps T (t+1)) :
    let P := G.reversibleScale i I.left I.right (repetitionCount T)
    G.mark i I.mid.right - G.mark i I.mid.left ≤ P ∧ ∃ p : ℕ, 2^p = P := by
  have hlen : (2^T)^2 ≤ I.right - I.left := by
    change _ ≤ I.gaps
    rw [len, ← Nat.pow_mul]
    unfold levelGaps
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have long : 256 ≤ I.gaps := len.symm ▸ levelGaps_lower (by omega : 4 ≤ T) (t+1)
  have ar : I.gaps = I.right - I.left := rfl
  have left : I.left + (I.right - I.left)/4 ≤ I.mid.left + 10 := by
    simp only [ColInterval.mid]
    omega
  have mid : I.mid.left ≤ I.mid.right := by
    simp only [ColInterval.mid]
    omega
  have right : I.mid.right + (I.right - I.left)/4 ≤ I.right + 10 := by
    simp only [ColInterval.mid]
    omega
  obtain ⟨low,_,⟨e,_,he⟩,_⟩ := G.interval_scale_bounds ht hn hi' hb hlen left mid right
  exact ⟨low.le,e,he⟩

theorem Offers.extend {u v : ℕ} (h : G.Offers i u v P Z)
    (hi' : i < H) (hau : a ≤ u) (hu : u < q) (hvb : v ≤ b) (hb : b < q) :
    G.Offers i a b P Z := by
  obtain ⟨U,N,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  exact ⟨U,N,h₁,h₂,h₃,h₄,h₅,Swaps.extend h₆ hi' hau hu hvb hb,
    fun sign => (h₇ sign).extend hi' hau hu hvb hb⟩

/-- Supply at a good level, with Z any lower bound on the two
neighboring child scales. This proves the bounds (18) and (19). -/
theorem good_swaps (G : MarkedGrid n H q) (I : ColInterval)
    (ht : 16 ≤ T) (hn : Nat.log 2 n + 1 ≤ T^3) (hi : 0 < i) (hh : i+1 < H)
    (hb : I.right < q) (len : I.gaps = levelGaps T (t+1)) (j : Fin (2^200))
    (hgood : ¬RankBad (G.childScore T I) H i j)
    (hZ : 0 < Z) (h₁ : Z ≤ G.childScore T I (i-1) j) (h₂ : Z ≤ G.childScore T I (i+1) j) :
    G.Offers i I.left I.right (G.reversibleScale i I.left I.right (repetitionCount T)) Z := by
  let score (k) := min (G.childScore T I (i-1) k) (G.childScore T I (i+1) k)
  have well : ¬ AmongFour score j := fun bad => hgood ⟨hi,hh,Or.inr (Or.inr bad)⟩
  obtain ⟨f,hf⟩ := four_of_not_amongFour well
  let L (k) := (I.child (f k).val).left - 1
  let R (k) := (I.child (f k).val).right + 1
  have ht' : 4 ≤ T := by omega
  have interior (k) : I.mid.left ≤ L k ∧ L k ≤ R k ∧ R k ≤ I.mid.right := by
    obtain ⟨hl,hr⟩ := ColInterval.child_enlarged ht' len (f k).isLt
    have eq := ColInterval.child_gaps len (f k).val
    have := levelGaps_lower ht' t
    unfold ColInterval.gaps at eq
    exact ⟨hl,by unfold L R; omega,hr⟩
  have sep (k l : Fin 4) (h : k < l) : R k < L l := by
    have eq := I.child_sep (Fin.lt_def.mp (f.strictMono h))
    unfold R L
    omega
  have long : 256 ≤ I.gaps := len.symm ▸ levelGaps_lower ht' (t+1)
  obtain ⟨left,right⟩ := ColInterval.mid_inside long
  have hm : I.mid.left ≤ I.mid.right := by
    obtain ⟨a,b,c⟩ := interior 0
    exact a.trans (b.trans c)
  obtain ⟨width,power⟩ := G.mid_bounds ht hn (by omega : i < H) hb len
  have enough (k) : Z ≤ score (f k) := (le_min h₁ h₂).trans (hf k)
  have up (k) : G.Tokens i (L k) (R k) ((Z+1)/2) (G.up i) := by
    have h := G.child_tokens ht' (by omega : i < H) (by omega : i-1 < H)
      (Or.inl (by omega)) hb len (f k) (le_min_iff.mp (enough k)).1
    rwa [stock, if_pos (by omega : i-1 < i)] at h
  have down (k) : G.Tokens i (L k) (R k) ((Z+1)/2) (G.down i) := by
    have h := G.child_tokens ht' (by omega : i < H) hh (Or.inr rfl) hb len (f k)
      (le_min_iff.mp (enough k)).2
    rwa [stock, if_neg (by omega : ¬i+1 < i)] at h
  have offers := G.four_swaps (by omega : i < H) (by omega : I.mid.right < q)
    L R interior sep hZ power width up down
  exact offers.extend (by omega) (by omega) (by omega) (by omega) hb

/-- Two strictly separated groups of the same type in a span of width
at most P. Each group has at least half the requested supply. -/
def TwoGroups (G : MarkedGrid n H q) (i a b : ℕ) (V : Finset ℕ) (P Z : ℕ) : Prop :=
  ∃ x y : Fin ((Z+1)/2) ↪ ℕ, ∀ s t, x s ∈ V ∧ y t ∈ V ∧
    G.mark i a ≤ G.pos i (x s) ∧ G.pos i (x s) < G.pos i (y t) ∧
    G.pos i (y t) ≤ G.mark i b ∧ G.pos i (y t) - G.pos i (x s) ≤ P

/-- Rank the children by just one neighbor to obtain the separated groups. -/
theorem good_groups (G : MarkedGrid n H q) (I : ColInterval) {h : ℕ}
    (ht : 16 ≤ T) (hn : Nat.log 2 n + 1 ≤ T^3) (hi : 0 < i) (hh : i+1 < H)
    (hb : I.right < q) (len : I.gaps = levelGaps T (t+1)) (j : Fin (2^200))
    (hgood : ¬RankBad (G.childScore T I) H i j)
    (adj : h+1 = i ∨ i+1 = h) (hZ : Z ≤ G.childScore T I h j) :
    G.TwoGroups i I.left I.right (G.stock i h)
      (G.reversibleScale i I.left I.right (repetitionCount T)) Z := by
  have well : ¬ AmongFour (G.childScore T I h) j := by
    intro bad
    apply hgood
    refine ⟨hi, hh, ?_⟩
    rcases adj with e|e
    · left
      rwa [show i-1 = h by omega]
    · exact Or.inr (Or.inl (e.symm ▸ bad))
  obtain ⟨f,hf⟩ := four_of_not_amongFour well
  have ht' : 4 ≤ T := by omega
  have tokens (k) := G.child_tokens ht' (by omega : i < H) (by omega : h < H)
    adj hb len (f k) (hZ.trans (hf k))
  obtain ⟨x,hx⟩ := tokens 0
  obtain ⟨y,hy⟩ := tokens 1
  have long : 256 ≤ I.gaps := len.symm ▸ levelGaps_lower ht' (t+1)
  obtain ⟨left,right⟩ := ColInterval.mid_inside long
  have lo₀ := (ColInterval.child_enlarged ht' len (f 0).isLt).1
  have hi₁ := (ColInterval.child_enlarged ht' len (f 1).isLt).2
  have sep := I.child_sep (Fin.lt_def.mp (f.strictMono (show (0 : Fin 4) < 1 by decide)))
  have len₀ := ColInterval.child_gaps len (f 0).val
  have len₁ := ColInterval.child_gaps len (f 1).val
  have := levelGaps_lower ht' t
  unfold ColInterval.gaps at len₀ len₁
  have ir : i < H := by omega
  have xa := G.mark_mono ir lo₀ (by omega)
  have yb := G.mark_mono ir hi₁ (by omega)
  have xy := G.strict i ((I.child (f 0).val).right+1) ((I.child (f 1).val).left-1)
    ir (by omega) (by omega)
  have l := G.mark_mono ir (show I.left ≤ I.mid.left by omega) (by omega)
  have r := G.mark_mono ir (show I.mid.right ≤ I.right by omega) hb
  have width := (G.mid_bounds ht hn ir hb len).1
  refine ⟨x,y,fun s u => ?_⟩
  obtain ⟨hxs,low,_hi⟩ := hx s
  obtain ⟨hyu,_lo,up⟩ := hy u
  exact ⟨hxs,hyu,l.trans (xa.trans low), _hi.trans_lt (xy.trans_le _lo),
    (up.trans yb).trans r, (tsub_le_tsub (up.trans yb) (xa.trans low)).trans width⟩

end MarkedGrid
end BDR.Sharp
