import BDR.Lower.Paths

/-! # Traversing a sequence of blocks -/
namespace BDR.Lower

structure Tour (n : ℕ) (atPoint : ℕ → Point) (seen step : ℕ → Selection)
    (X Y : ℕ → Bag) : Prop where
  init : seen 0 = 0
  add : ∀ i < n, seen (i+1) = seen i + step i
  block : ∀ i < n, Along (atPoint i) (atPoint (i+1)) (step i) (X i) (Y i)

def gain (X Y : ℕ → Bag) (i : ℕ) := pref i (fun j => defect (X j) (Y j))

@[simp] theorem gain_zero (X Y : ℕ → Bag) : gain X Y 0 = 0 := pref_zero _
theorem gain_step (X Y : ℕ → Bag) (i : ℕ) :
    gain X Y (i+1) = gain X Y i + defect (X i) (Y i) := pref_step _ _

namespace Tour
variable {n : ℕ} {pt : ℕ → Point} {pre step : ℕ → Selection} {X Y : ℕ → Bag}
  (h : Tour n pt pre step X Y)
include h

theorem prefix_link {k : ℕ} (hk : k ≤ n) :
    Link (pt 0) (pt k) (pre k) (gain X Y k) := by
  induction k with
  | zero => rw [h.init,gain_zero]; exact Link.nil _
  | succ k ih =>
    rw [h.add k hk,gain_step]
    exact (ih (by omega)).join (h.block k hk).link

theorem forward {a : ℕ → ℤ} (pass : ∀ i < n, Pass (X i) (Y i) (a i) (a (i+1)))
    (p : 0 ≤ a 0) : Crosses (pt 0) (pre n) (a 0) (a n) := by
  suffices ∀ k ≤ n, Crosses (pt 0) (pre k) (a 0) (a k) from this n le_rfl
  intro k hk
  induction k with
  | zero => rw [h.init]; exact (Clear.nil _).cross _ p
  | succ k ih =>
    rw [h.add k hk]
    exact (h.prefix_link (by omega : k ≤ n)).glue (h.block k hk).link
      (ih (by omega)) (((h.block k hk).same _ _).mpr (pass _ hk))

theorem backward {d : ℤ} (v : Crosses (pt 0) (pre n) d d) :
    ∃ a : ℕ → ℤ, a 0 = d ∧ a n = d ∧ ∀ i < n, Pass (X i) (Y i) (a i) (a (i+1)) := by
  have w := v.ends
  rw [(h.prefix_link le_rfl).score] at w
  refine ⟨fun k => d+gain X Y k,by simp,w.symm,?_⟩
  suffices ∀ k ≤ n, Crosses (pt 0) (pre k) d (d+gain X Y k) →
      ∀ i < k, Pass (X i) (Y i) (d+gain X Y i) (d+gain X Y (i+1)) from
    this _ le_rfl (by rw [← w]; exact v)
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    intro e i hi
    rw [h.add k hk] at e
    have s := (h.prefix_link (by omega : k ≤ n)).split e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
    · exact ((h.block _ hk).same _ _).mp s.2
    · exact ih (by omega) s.1 _ l

end Tour

namespace Plan
variable (p : Plan) {v : Margins}

theorem tourA (h : p.Sized v) :
    Tour (p.f+1) p.posA (p.pathA v).before (p.pathA v).stepA v.ax v.ay :=
  ⟨Groups.before_zero _,fun i _ => Groups.a_next _ i,fun _ hi => p.alongA h (Nat.le_of_lt_succ hi)⟩

theorem tourB (h : p.Sized v) :
    Tour p.f p.posB (p.pathB v).turn (p.pathB v).stepB (fun i => v.bx (i+1)) v.byCol :=
  ⟨p.initialB _,fun i _ => Groups.b_next _ i,fun _ hi => p.alongB h hi⟩

def gainA (_p : Plan) (v : Margins) := gain v.ax v.ay
def gainB (_p : Plan) (v : Margins) := gain (fun i => v.bx (i+1)) v.byCol

theorem wholeA (h : p.Sized v) :
    Link (0,0) (p.m,p.ra) ((p.pathA v).before (p.f+1)) (p.gainA v (p.f+1)) := by
  simpa only [posA_zero,posA_end,gainA] using (p.tourA h).prefix_link le_rfl

theorem wholeB (h : p.Sized v) :
    Link (p.start,0) (p.m,p.rb) ((p.pathB v).before (p.f+1)) (p.gainB v p.f) := by
  simpa only [posB_zero,posB_end,gainB,p.endB v] using (p.tourB h).prefix_link le_rfl

end Plan
end BDR.Lower
