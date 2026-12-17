import BDR.Layout
import BDR.Many

/-! # Recovering ordered tracks after reuniting copies

The coordinates `x,y` refer to the split vertices. The coordinates
`X,Y` are positions along the original public paths, in path order.
Intervals in the conclusion include both end positions. -/

namespace BDR.Layout

variable {E : Type}

/-- Reuniting copies preserves weak order, and crossings have distinct
original endpoints on both paths. -/
structure Coordinates (x y X Y : E → ℕ) : Prop where
  monoX : ∀ a b, x a < x b → X a ≤ X b
  monoY : ∀ a b, y a < y b → Y a ≤ Y b
  cross : ∀ a b, x a < x b → y b < y a → X a < X b ∧ Y b < Y a

/-- Closed intervals on alternating paths. The chosen contact of
interface `i` on track `j` meets both corresponding intervals. -/
structure Tracks (X Y : E → ℕ) (tag : E → Bool) (H q : ℕ) where
  isX : ℕ → Bool
  lo : ℕ → ℕ → ℕ
  hi : ℕ → ℕ → ℕ
  contact : ℕ → ℕ → E
  family : Bool
  alt : ∀ i, i+1 < H → isX i ≠ isX (i+1)
  pos : ∀ i j, i < H → j < q → lo i j ≤ hi i j
  endpoints : ∀ i j, i < H → j < q →
    ∃ a b, lo i j = (if isX i then X a else Y a) ∧ hi i j = (if isX i then X b else Y b)
  ordered : ∀ i j k, i < H → j < k → k < q → hi i j < lo i k
  later : ∀ i l j k, i < l → l < H → isX i = isX l → j < q → k < q → hi i j < lo l k
  first : ∀ i j, i+1 < H → j < q →
    lo i j ≤ (if isX i then X (contact i j) else Y (contact i j)) ∧
      (if isX i then X (contact i j) else Y (contact i j)) ≤ hi i j
  second : ∀ i j, i+1 < H → j < q →
    lo (i+1) j ≤ (if isX (i+1) then X (contact i j) else Y (contact i j)) ∧
      (if isX (i+1) then X (contact i j) else Y (contact i j)) ≤ hi (i+1) j
  tags : ∀ i j, i+1 < H → j < q → tag (contact i j) = (if isX i then family else !family)

variable {x y X Y r time : E → ℕ} {tag : E → Bool} {H q : ℕ}

private def onX (m : ℕ) : Bool := decide (m % 2 = 0)

private def coord (X Y : E → ℕ) (m : ℕ) (a : E) :=
  if onX m then X a else Y a

private theorem opposite (m : ℕ) : onX m ≠ onX (m+1) := by
  unfold onX
  simp only [ne_eq, decide_eq_decide]
  omega

/-- Within a row, time determines the order of split vertices.
Across rows of the same path, the row index determines it. -/
private theorem rank_lt {pos row : E → ℕ}
    (inj : Function.Injective pos)
    (roword : ∀ a b, pos a < pos b → row a ≤ row b)
    (timeord : ∀ a b, row a = row b → pos a < pos b → time a < time b)
    (a b : E) (ab : row a < row b ∨ (row a = row b ∧ time a < time b)) :
    pos a < pos b := by
  rcases lt_trichotomy (pos a) (pos b) with lt | eq | gt
  · exact lt
  · have := inj eq
    subst b
    omega
  · have := roword b a gt
    rcases ab with h | ⟨h,lt⟩
    · omega
    exact False.elim ((timeord b a h.symm gt).not_ge lt.le)

private theorem touches_x {e : E} {m : ℕ} (hm : onX m = true)
    (he : r e = m ∨ r e + 1 = m) : xr r e = m := by
  simp [onX] at hm
  unfold xr
  split <;> omega

private theorem touches_y {e : E} {m : ℕ} (hm : onX m = false)
    (he : r e = m ∨ r e + 1 = m) : yr r e = m := by
  simp [onX] at hm
  unfold yr
  split <;> omega

private theorem coord_mono (ord : Ordered x y tag) (rows : Rows x y tag r)
    (times : Times x y r time) (coords : Coordinates x y X Y)
    {m l : ℕ} {a b : E} (ha : r a = m ∨ r a + 1 = m)
    (hb : r b = l ∨ r b + 1 = l) (same : onX m = onX l)
    (lt : m < l ∨ (m = l ∧ time a < time b)) : coord X Y m a ≤ coord X Y l b := by
  unfold coord
  cases hm : onX m with
  | true =>
    rw [← same, hm]
    apply coords.monoX
    apply rank_lt ord.injX rows.monoX times.monoX
    rw [touches_x hm ha, touches_x (same.symm.trans hm) hb]
    exact lt
  | false =>
    rw [← same, hm]
    apply coords.monoY
    apply rank_lt ord.injY rows.monoY times.monoY
    rw [touches_y hm ha, touches_y (same.symm.trans hm) hb]
    exact lt

/-- Contact `a` leaves row `m` for its successor. Contact `b` comes
from its predecessor. If `a` was met first on row `m`, they cross. -/
private theorem strict_cross (ord : Ordered x y tag) (rows : Rows x y tag r)
    (times : Times x y r time) (coords : Coordinates x y X Y)
    {m : ℕ} {a b : E} (ha : r a = m) (hb : r b + 1 = m) (lt : time a < time b) :
    coord X Y m a < coord X Y m b := by
  unfold coord
  cases hm : onX m with
  | true =>
    have hx : x a < x b := by
      apply rank_lt ord.injX rows.monoX times.monoX
      exact Or.inr ⟨(touches_x hm (Or.inl ha)).trans (touches_x hm (Or.inr hb)).symm, lt⟩
    have hy : y b < y a := by
      apply rank_lt ord.injY rows.monoY times.monoY
      left
      simp [onX] at hm
      unfold yr
      split <;> split <;> omega
    exact (coords.cross a b hx hy).1
  | false =>
    have hy : y a < y b := by
      apply rank_lt ord.injY rows.monoY times.monoY
      exact Or.inr ⟨(touches_y hm (Or.inl ha)).trans (touches_y hm (Or.inr hb)).symm, lt⟩
    have hx : x b < x a := by
      apply rank_lt ord.injX rows.monoX times.monoX
      left
      simp [onX] at hm
      unfold xr
      split <;> split <;> omega
    exact (coords.cross b a hx hy).2

/-- Remove the dependent indices outside the finite rectangle. No value
outside this rectangle will be used. -/
private theorem indexed (many : Many r time H q) :
    ∃ (b : ℕ) (e : ℕ → ℕ → E),
      (∀ i j, i ≤ H → j < 3*q+2 → r (e i j) = b+i) ∧
      (∀ i i' j j', i ≤ H → i' ≤ H → j < j' → j' < 3*q+2 →
        time (e i j) < time (e i' j')) := by
  obtain ⟨b,f,rf,tf⟩ := many
  let e := fun i j => f ⟨min i H,by omega⟩ ⟨min j (3*q+1),by omega⟩
  refine ⟨b,e,?_,?_⟩
  · intro i j hi _
    unfold e
    rw [rf]
    exact congrArg (b+·) (min_eq_left hi)
  · intro i i' j j' _ _ lt bound
    apply tf
    change min j (3*q+1) < min j' (3*q+1)
    omega

private theorem choose_family {b : ℕ} {e : ℕ → ℕ → E} (rows : Rows x y tag r)
    (rf : ∀ i j, i ≤ H → j < 3*q+2 → r (e i j) = b+i) :
    ∃ family, ∀ i j, i+1 < H → j < q →
      tag (e (i+1) (3*j+2)) = (if onX (b+i+1) then family else !family) := by
  let family := if onX (b+1) then tag (e 1 0) else !tag (e 1 0)
  have base : tag (e 1 0) = (if onX (b+1) then family else !family) := by
    unfold family
    cases onX (b+1) <;> simp
  have aux (i : ℕ) (hi : i+1 < H) :
      tag (e (i+1) 0) = (if onX (b+i+1) then family else !family) := by
    induction i with
    | zero => exact base
    | succ i ih =>
      have prev := ih (by omega)
      have htag : tag (e (i+1) 0) ≠ tag (e (i+1+1) 0) := by
        apply rows.alt
        rw [rf _ _ (by omega) (by omega), rf _ _ (by omega) (by omega)]
        omega
      have hflip := opposite (b+i+1)
      change tag (e (i+1+1) 0) =
        (if onX (b+i+1+1) then family else !family)
      cases h₁ : onX (b+i+1) <;> cases h₂ : onX (b+i+1+1) <;>
        cases h₃ : family <;> simp_all
  refine ⟨family, fun i j hi hj => Eq.trans (rows.same _ _ ?_) (aux i hi)⟩
  rw [rf _ _ (by omega) (by omega), rf _ _ (by omega) (by omega)]

/-- Keep the middle `H` rows and the contacts of groups `3*j+2`.
On each row use the incoming endpoint of group `3*j+1` and the
outgoing endpoint of group `3*j+3` as bounds. These intervals contain
the selected endpoints. Each consecutive pair of bounds is strictly
separated by a crossing, even after arbitrarily many copies coincide. -/
theorem extract_tracks (ord : Ordered x y tag) (rows : Rows x y tag r)
    (times : Times x y r time) (coords : Coordinates x y X Y)
    (many : Many r time H q) : Nonempty (Tracks X Y tag H q) := by
  obtain ⟨b,e,rf,tf⟩ := indexed many
  let m := fun i => b+i+1
  let incoming := fun i j => coord X Y (m i) (e i j)
  let outgoing := fun i j => coord X Y (m i) (e (i+1) j)
  let lo := fun i j => incoming i (3*j+1)
  let hi := fun i j => outgoing i (3*j+3)
  have inRow {i j : ℕ} (hi : i < H) (hj : j < 3*q+2) : r (e i j) + 1 = m i := by
    rw [rf i j hi.le hj]
  have outRow {i j : ℕ} (hi : i < H) (hj : j < 3*q+2) : r (e (i+1) j) = m i :=
    rf (i+1) j hi hj
  have cross {i j k : ℕ} (hi : i < H) (lt : j < k) (hk : k < 3*q+2) :
      outgoing i j < incoming i k :=
    strict_cross ord rows times coords (outRow hi (lt_trans lt hk)) (inRow hi hk)
      (tf (i+1) i j k hi hi.le lt hk)
  have weak {i j k l u : ℕ} (hi : i < H) (lt : j < k) (hk : k < 3*q+2)
      (hl : l = i ∨ l = i+1) (hu : u = i ∨ u = i+1) :
      coord X Y (m i) (e l j) ≤ coord X Y (m i) (e u k) := by
    apply coord_mono ord rows times coords
    · rcases hl with h' | h' <;> rw [h']
      · exact Or.inr (inRow hi (lt_trans lt hk))
      · exact Or.inl (outRow hi (lt_trans lt hk))
    · rcases hu with h' | h' <;> rw [h']
      · exact Or.inr (inRow hi hk)
      · exact Or.inl (outRow hi hk)
    · rfl
    · exact Or.inr ⟨rfl,tf l u j k (by omega) (by omega) lt hk⟩
  obtain ⟨family,tags⟩ := choose_family rows rf
  refine ⟨⟨fun i => onX (m i),lo,hi,fun i j => e (i+1) (3*j+2),family,
    fun i _ => opposite (m i),?_,?_,?_,?_,?_,?_,tags⟩⟩
  · intro i j hi' hj
    exact weak hi' (by omega) (by omega) (Or.inl rfl) (Or.inr rfl)
  · intro i j _ _
    exact ⟨e i (3*j+1),e (i+1) (3*j+3),rfl,rfl⟩
  · intro i j k hi' hj hk
    exact cross hi' (by omega) (by omega)
  · intro i l j k hil hl same hj hk
    have middle : incoming i (3*q+1) ≤ outgoing l 0 :=
      coord_mono ord rows times coords
        (Or.inr (inRow (hil.trans hl) (by omega))) (Or.inl (outRow hl (by omega)))
        same (Or.inl (by unfold m; omega))
    exact lt_trans (cross (hil.trans hl) (by omega) (by omega))
      (lt_of_le_of_lt middle (cross hl (by omega) (by omega)))
  · intro i j hi' hj
    exact ⟨weak (Nat.lt_of_succ_lt hi') (by omega) (by omega) (Or.inl rfl) (Or.inr rfl),
      weak (Nat.lt_of_succ_lt hi') (by omega) (by omega) (Or.inr rfl) (Or.inr rfl)⟩
  · intro i j hi' hj
    exact ⟨weak hi' (by omega) (by omega) (Or.inl rfl) (Or.inl rfl),
      weak hi' (by omega) (by omega) (Or.inl rfl) (Or.inr rfl)⟩

end BDR.Layout
