import BDR.Lower.RecoverLines

/-!
# Assembling the recovered cores

The witnesses for individual lines use disjoint sets of occurrences.
Choose them independently and restore the groups in their original
order. The cut tests on the two whole boards then restrict to the
cores, with the same slack passed from one core to the next.
-/
namespace BDR.Lower

theorem choose_lines {n : ℕ} {P : ℕ → Bag → Bag → Prop}
    (h : ∀ i < n, ∃ x y, P i x y) :
    ∃ x y : ℕ → Bag, ∀ i < n, P i (x i) (y i) := by
  have t (i : ℕ) : ∃ x y, i < n → P i x y := by
    by_cases v : i < n
    · obtain ⟨x,y,s⟩ := h i v
      exact ⟨x,y,fun _ => s⟩
    · exact ⟨0,0,fun e => (v e).elim⟩
  exact ⟨fun i => (t i).choose,fun i => (t i).choose_spec.choose,
    fun i => (t i).choose_spec.choose_spec⟩

theorem Groups.before_eq {n : ℕ} {a b : Layout}
    (x : ∀ i < n, a.X i = b.X i) (y : ∀ i < n, a.Y i = b.Y i)
    (z : ∀ i < n, a.P i = b.P i) : a.before n = b.before n := by
  simp only [Groups.before,Groups.rows,Groups.cols,pref_eq x,pref_eq y,pref_eq z]

namespace Plan.Validated

theorem recover {p : Plan} {a b : Layout} (h : p.Validated a b p.g)
    (r : p.Rough a) : feasible p.f p.L p.J p.g := by
  have e := h.exact_counts r
  obtain ⟨s,t⟩ := h.witnesses e
  obtain ⟨ax,bx,x⟩ := choose_lines s
  obtain ⟨ay,byCol,y⟩ := choose_lines t
  let v : Margins := ⟨ax,ay,bx,byCol⟩
  have m : p.Division v :=
    ⟨(x 0 (by omega)).first rfl,(y p.f (by omega)).last rfl,
      fun i hi u => (x i (by omega)).share hi,fun i hi => (y i (by omega)).share hi⟩
  have g := p.sized_of_counts m
    (fun i hi => ⟨(x i (by omega)).left,(y i (by omega)).left⟩)
    (fun i hi => ⟨(x (i+1) (by omega)).right (by omega),(y i (by omega)).right hi⟩)
  apply p.feasible_of_recovered h g
  · exact Groups.before_eq (fun i hi => (x i hi).A) (fun i hi => (y i hi).A)
      (fun _ hi => (h.same_probes e (Nat.le_of_lt_succ hi)).1)
  · exact Groups.before_eq (fun i hi => (x i hi).B) (fun i hi => (y i hi).B)
      (fun _ hi => (h.same_probes e (Nat.le_of_lt_succ hi)).2)

end Plan.Validated
end BDR.Lower
