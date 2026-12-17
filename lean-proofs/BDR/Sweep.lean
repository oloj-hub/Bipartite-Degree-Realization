import BDR.SweepDefs
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# Sweeping a contact layout with few complete groups

Partition the rows into blocks of height H+2. On each row, mark its first
vertex and its last vertex in each group that meets the row. In that group
no unmarked contact crosses the omitted interface. Sweep the upper portion
of block b at stage b and the lower portion at stage b+1. In particular,
a contact crossing a block boundary has the same stage at its two ends.
-/

namespace BDR.Layout

variable {E : Type} {H q : ℕ}

private structure Scan (E : Type) (H q : ℕ) where
  r : E → ℕ
  time : E → ℕ
  group : ℕ → ℕ → ℕ
  hole : ℕ → ℕ → ℕ
  height : 2 ≤ H
  inj : Function.Injective time
  count : ∀ b t, group b t < 3*q+2
  mono : ∀ b, Monotone (group b)
  inside : ∀ b g, b*(H+2) ≤ hole b g ∧ hole b g + 1 < (b+1)*(H+2)
  omitted : ∀ b e f, r e = hole b (group b (time e)) →
    group b (time e) = group b (time f) → time f ≤ time e

namespace Scan

variable (p : Scan E H q) {v w : E × Bool}

private def blk (v : E × Bool) := row p.r v / (H+2)
private def tm (v : E × Bool) := p.time v.1
private def grp (v : E × Bool) := p.group (p.blk v) (p.tm v)
private def cut (v : E × Bool) := p.hole (p.blk v) (p.grp v)
private def stage (v : E × Bool) :=
  if row p.r v ≤ p.cut v then p.blk v else p.blk v + 1

private def First (v : E × Bool) : Prop :=
  ∀ w, row p.r w = row p.r v → p.tm v ≤ p.tm w
private def Last (v : E × Bool) : Prop :=
  ∀ w, row p.r w = row p.r v → p.grp w = p.grp v → p.tm w ≤ p.tm v
private def Mark (v : E × Bool) : Prop := p.First v ∨ p.Last v

private theorem same_vertex (hr : row p.r v = row p.r w) (ht : p.tm v = p.tm w) :
    v = w := by
  obtain ⟨a, s⟩ := v
  obtain ⟨b, t⟩ := w
  have he : a = b := p.inj ht
  subst b
  cases s <;> cases t <;> simp [row] at hr ⊢

private theorem block_bounds (v : E × Bool) :
    p.blk v * (H+2) ≤ row p.r v ∧ row p.r v < (p.blk v + 1) * (H+2) := by
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < H+2)).mp (Nat.lt_succ_self _)

private theorem stage_bounds (v : E × Bool) :
    p.blk v ≤ p.stage v ∧ p.stage v ≤ p.blk v+1 := by
  unfold stage
  split <;> omega

private theorem nearby (h : row p.r w ≤ row p.r v + 4) :
    p.blk w ≤ p.blk v + 1 := by
  by_contra! hn
  have hm := Nat.mul_le_mul_right (H+2) hn
  rw [Nat.succ_mul] at hm
  have h₁ := (p.block_bounds v).2
  have h₂ := (p.block_bounds w).1
  have hH := p.height
  omega

private theorem same_block (h : row p.r v = row p.r w) : p.blk v = p.blk w := by
  simp only [blk, h]

private theorem row_range (v : E × Bool) :
    p.r v.1 ≤ row p.r v ∧ row p.r v ≤ p.r v.1 + 1 := by
  unfold row
  split <;> omega

/-- Two consecutive unmarked vertices on a public path stay in one group
on one row. Their order in that row leaves no intervening contact time. -/
private theorem consecutive (hc : Consecutive p.r p.time v w)
    (hv : ¬p.Mark v) :
    p.stage v = p.stage w ∧ p.tm v < p.tm w ∧
      ∀ z, row p.r z = row p.r v → p.tm v < p.tm z → p.tm w ≤ p.tm z := by
  obtain ⟨_, _, hbefore, gap⟩ := hc
  have nlast : ¬p.Last v := fun h => hv (Or.inr h)
  unfold Last at nlast
  push Not at nlast
  obtain ⟨z, hrz, hgz, htz⟩ := nlast
  have stop : ∀ u, row p.r u = row p.r v → p.tm v < p.tm u → ¬Before p.r p.time u w :=
    fun u hr hu => gap u (by rw [hr]) (.inr ⟨hr.symm, hu⟩)
  rcases hbefore with h | ⟨hr, ht⟩
  · exact (stop z hrz htz (.inl (hrz.trans_lt h))).elim
  have tail (u) (hu : row p.r u = row p.r v) (htu : p.tm v < p.tm u) :
      p.tm w ≤ p.tm u :=
    le_of_not_gt fun h => stop u hu htu (.inr ⟨hu.trans hr, h⟩)
  have hb := p.same_block hr
  have hg : p.grp v = p.grp w := by
    have he := hgz
    unfold grp at he ⊢
    rw [p.same_block hrz] at he
    rw [← hb]
    exact le_antisymm (p.mono _ (le_of_lt ht)) ((p.mono _ (tail z hrz htz)).trans he.le)
  refine ⟨?_, ht, tail⟩
  simp only [stage, cut, hr, hb, hg]
  rfl

/-- An unmarked contact internal to a block cannot cross a cut. At a
block boundary the two stage numbers agree by construction. -/
private theorem contact_forward (same : v.1 = w.1) (hr : row p.r v ≤ row p.r w)
    (hv : ¬p.Mark v) : p.stage v = p.stage w := by
  have ht : p.tm v = p.tm w := congrArg p.time same
  have rv := p.row_range v
  have rw' := p.row_range w
  rw [← same] at rw'
  have hrw : row p.r w ≤ row p.r v + 1 := by omega
  by_cases hb : p.blk v = p.blk w
  · have hcut : p.cut v = p.cut w := by simp only [cut, grp, ht, hb]
    by_cases h : row p.r v ≤ p.cut v
    · have h' : row p.r w ≤ p.cut w := by
        by_contra! hn
        have he : p.r v.1 = p.cut v := by omega
        apply hv
        right
        intro z hz hg
        unfold grp at hg
        rw [p.same_block hz] at hg
        exact p.omitted (p.blk v) v.1 z.1 he hg.symm
      simp only [stage, if_pos h, if_pos h', hb]
    · have h' : ¬row p.r w ≤ p.cut w := by omega
      simp only [stage, if_neg h, if_neg h', hb]
  · have hle : p.blk v ≤ p.blk w := Nat.div_le_div_right hr
    have he : p.blk w = p.blk v + 1 := by
      have := p.nearby (show row p.r w ≤ row p.r v + 4 by omega)
      omega
    have lo := (p.block_bounds w).1
    rw [he] at lo
    have hi := (p.block_bounds v).2
    have cv : p.cut v + 1 < (p.blk v + 1)*(H+2) := (p.inside _ _).2
    have cw : p.blk w * (H+2) ≤ p.cut w := (p.inside _ _).1
    rw [he] at cw
    have hv' : ¬row p.r v ≤ p.cut v := by omega
    have hw' : row p.r w ≤ p.cut w := by omega
    simp only [stage, if_neg hv', if_pos hw', he]

/-- At event x the scan has reached contact time tm x within stage stage x.
An unmarked vertex stays until the next event on its row, inclusively. -/
private def Active (x v : E × Bool) : Prop :=
  p.stage v = p.stage x ∧ p.tm v ≤ p.tm x ∧
  ∀ z, row p.r z = row p.r v → p.tm v < p.tm z → p.tm x ≤ p.tm z

private def Present (x v : E × Bool) : Prop :=
  p.stage x ≤ p.blk v + 2 ∧ p.blk v ≤ p.stage x + 1 ∧ (p.Mark v ∨ p.Active x v)

private theorem present_active {x : E × Bool} (h : p.Active x v) : p.Present x v := by
  have hb := p.stage_bounds v
  have := h.1
  exact ⟨by omega, by omega, Or.inr h⟩

private theorem own (x : E × Bool) : p.Present x x :=
  p.present_active ⟨rfl, le_rfl, fun _ _ h => h.le⟩

private theorem present_mark (hv : p.Mark v)
    (hvw : row p.r v ≤ row p.r w + 4) (hwv : row p.r w ≤ row p.r v + 4) :
    p.Present w v := by
  have := p.stage_bounds w
  have h₁ := p.nearby hvw
  have h₂ := p.nearby hwv
  exact ⟨by omega, by omega, Or.inl hv⟩

private theorem present_path (hc : Consecutive p.r p.time v w) :
    p.Present w v := by
  by_cases hv : p.Mark v
  · have hle : row p.r v ≤ row p.r w :=
      hc.2.2.1.elim (fun h => h.le) (fun h => h.1.le)
    exact p.present_mark hv (by omega) hc.2.1
  obtain ⟨hs, ht, hnext⟩ := p.consecutive hc hv
  exact p.present_active ⟨hs, ht.le, hnext⟩

private theorem present_edge {G : SimpleGraph (E × Bool)}
    (edges : LocalEdges p.r p.time G) (h : G.Adj v w) :
    ∃ x, p.Present x v ∧ p.Present x w := by
  rcases edges v w h with same | path | path
  · have rv := p.row_range v
    have rw' := p.row_range w
    rw [← same] at rw'
    by_cases hv : p.Mark v
    · exact ⟨w, p.present_mark hv (by omega) (by omega), p.own w⟩
    by_cases hw : p.Mark w
    · exact ⟨v, p.own v, p.present_mark hw (by omega) (by omega)⟩
    have hs : p.stage v = p.stage w := by
      rcases le_total (row p.r v) (row p.r w) with hle | hle
      · exact p.contact_forward same hle hv
      · exact (p.contact_forward same.symm hle hw).symm
    have ht : p.tm v = p.tm w := congrArg p.time same
    exact ⟨w, p.present_active ⟨hs, ht.le, fun _ _ h' => ht.symm.le.trans h'.le⟩,
      p.own w⟩
  · exact ⟨w, p.present_path path, p.own w⟩
  · exact ⟨v, p.own v, p.present_path path⟩

private def key (x : E × Bool) : ℕ ×ₗ ℕ := toLex (p.stage x, p.tm x)

private theorem present_between {x y z : E × Bool} (hxy : p.key x ≤ p.key y)
    (hyz : p.key y ≤ p.key z) (hx : p.Present x v) (hz : p.Present z v) :
    p.Present y v := by
  have le₁ : p.stage x < p.stage y ∨ p.stage x = p.stage y ∧ p.tm x ≤ p.tm y :=
    Prod.Lex.toLex_le_toLex.mp hxy
  have le₂ : p.stage y < p.stage z ∨ p.stage y = p.stage z ∧ p.tm y ≤ p.tm z :=
    Prod.Lex.toLex_le_toLex.mp hyz
  have h₁ := hx.2.1
  have h₂ := hz.1
  rcases hx.2.2 with ma | ax
  · exact ⟨by omega, by omega, Or.inl ma⟩
  rcases hz.2.2 with ma | az
  · exact ⟨by omega, by omega, Or.inl ma⟩
  obtain ⟨sx, tx, _⟩ := ax
  obtain ⟨sz, _, stop⟩ := az
  apply p.present_active
  refine ⟨by omega, by omega, fun u hr ht => ?_⟩
  exact le_trans (by omega : p.tm y ≤ p.tm z) (stop u hr ht)

/-- One slot for the first vertex, one per group for its last vertex,
and two more for unmarked vertices strictly before and at the scan time. -/
private noncomputable def slot (x v : E × Bool) : ℕ := by
  classical
  exact if p.First v then 0 else if p.Last v then p.grp v + 1 else
    if p.tm v < p.tm x then 3*q+3 else 3*q+4

private theorem slot_lt (x v : E × Bool) : p.slot x v < 3*q+5 := by
  have hb : p.grp v < 3*q+2 := p.count _ _
  unfold slot
  split_ifs <;> omega

private theorem slot_spec {x : E × Bool} (hv : p.Present x v) :
    (p.slot x v = 0 ∧ p.First v) ∨
    (p.slot x v = p.grp v + 1 ∧ p.Last v) ∨
    (p.slot x v = 3*q+3 ∧ p.Active x v ∧ p.tm v < p.tm x) ∨
    (p.slot x v = 3*q+4 ∧ p.tm v = p.tm x) := by
  classical
  unfold slot
  by_cases hf : p.First v
  · exact Or.inl ⟨if_pos hf, hf⟩
  rw [if_neg hf]
  by_cases hl : p.Last v
  · exact Or.inr (Or.inl ⟨if_pos hl, hl⟩)
  rw [if_neg hl]
  have ha := hv.2.2.resolve_left (fun h => h.elim hf hl)
  by_cases ht : p.tm v < p.tm x
  · exact Or.inr (Or.inr (Or.inl ⟨if_pos ht, ha, ht⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨if_neg ht, ha.2.1.eq_or_lt.resolve_right ht⟩))

private theorem same_slot {x : E × Bool} (hv : p.Present x v) (hw : p.Present x w)
    (hr : row p.r v = row p.r w) (he : p.slot x v = p.slot x w) : v = w := by
  have bv : p.grp v < 3*q+2 := p.count _ _
  have bw : p.grp w < 3*q+2 := p.count _ _
  apply p.same_vertex hr
  rcases p.slot_spec hv with ⟨sv, fv⟩ | ⟨sv, lv⟩ | ⟨sv, av, tv⟩ | ⟨sv, tv⟩ <;>
    rcases p.slot_spec hw with ⟨sw, fw⟩ | ⟨sw, lw⟩ | ⟨sw, aw, tw⟩ | ⟨sw, tw⟩
  all_goals try omega
  · exact le_antisymm (fv w hr.symm) (fw v hr)
  · exact le_antisymm (lw v hr (by omega)) (lv w hr.symm (by omega))
  · rcases lt_trichotomy (p.tm v) (p.tm w) with h | h | h
    · exact (tw.not_ge (av.2.2 w hr.symm h)).elim
    · exact h
    · exact (tv.not_ge (aw.2.2 v hr h)).elim

private def base (x : E × Bool) := (p.stage x - 2)*(H+2)

private theorem row_bounds {x : E × Bool} (hv : p.Present x v) :
    p.base x ≤ row p.r v ∧ row p.r v < p.base x + 4*(H+2) := by
  obtain ⟨hs, hb, _⟩ := hv
  obtain ⟨lo, hi⟩ := p.block_bounds v
  constructor
  · exact (Nat.mul_le_mul_right (H+2) (show p.stage x - 2 ≤ p.blk v by omega)).trans lo
  · unfold base
    rw [← Nat.add_mul]
    exact hi.trans_le (Nat.mul_le_mul_right _ (by omega))

variable [Fintype E]

private noncomputable def bag (x : E × Bool) : Finset (E × Bool) := by
  classical
  exact Finset.univ.filter (p.Present x)

private theorem mem_bag {x : E × Bool} : v ∈ p.bag x ↔ p.Present x v := by
  classical
  simp only [bag, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem bag_card (x : E × Bool) :
    (p.bag x).card ≤ 4*(H+2)*(3*q+5) := by
  let slots := Finset.range (4*(H+2)) ×ˢ Finset.range (3*q+5)
  have he : slots.card = 4*(H+2)*(3*q+5) := by simp [slots]
  rw [← he]
  apply Finset.card_le_card_of_injOn (fun v => (row p.r v - p.base x, p.slot x v))
  · intro v hv
    have h := p.row_bounds (p.mem_bag.mp hv)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
      Finset.mem_range.mpr (p.slot_lt x v)⟩
  · intro v hv w hw h
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj h
    have hv' := p.mem_bag.mp hv
    have hw' := p.mem_bag.mp hw
    have h₁ := (p.row_bounds hv').1
    have h₂ := (p.row_bounds hw').1
    exact p.same_slot hv' hw' (by omega) he₂

/-- Sample only the events of actual vertices, retaining duplicate
events at tied times. Every edge is seen at one of these events. -/
private theorem decompose {G : SimpleGraph (E × Bool)} (edges : LocalEdges p.r p.time G)
    {k : ℕ} (hk : 4*(H+2)*(3*q+5) ≤ k+1) : HasPathwidthAtMost G k := by
  classical
  let e₀ := (Fintype.equivFin (E × Bool)).symm
  let e := (Tuple.sort (p.key ∘ e₀)).trans e₀
  have sorted : Monotone (p.key ∘ e) := Tuple.monotone_sort (p.key ∘ e₀)
  refine ⟨Fintype.card (E × Bool), fun i => p.bag (e i), ?_, fun i =>
    (p.bag_card (e i)).trans hk⟩
  constructor
  · intro v
    obtain ⟨i, rfl⟩ := e.surjective v
    exact ⟨i, p.mem_bag.mpr (p.own _)⟩
  · intro v w h
    obtain ⟨x, hv, hw⟩ := p.present_edge edges h
    obtain ⟨i, rfl⟩ := e.surjective x
    exact ⟨i, p.mem_bag.mpr hv, p.mem_bag.mpr hw⟩
  · intro v i j l hij hjl hi hl
    exact p.mem_bag.mpr (p.present_between (sorted hij) (sorted hjl)
      (p.mem_bag.mp hi) (p.mem_bag.mp hl))

end Scan

/-- Few complete groups give a decomposition with at most four blocks
of marks and at most two additional vertices per row in these blocks. -/
theorem sweep_bags [Fintype E] {G : SimpleGraph (E × Bool)} {r time : E → ℕ}
    (hH : 2 ≤ H) (inj : Function.Injective time)
    (edges : LocalEdges r time G) (few : Few r time H q)
    {k : ℕ} (hk : 4*(H+2)*(3*q+5) ≤ k+1) : HasPathwidthAtMost G k := by
  obtain ⟨group, hole, count, mono, inside, omitted⟩ := few
  let p : Scan E H q := ⟨r, time, group, hole, hH, inj, count, mono, inside, omitted⟩
  exact p.decompose edges hk

/-- Width bound for an expanded layout of contacts. The spare capacity
allows subsequent restoration of grades without contacts. -/
theorem sweep [Fintype E] {G : SimpleGraph (E × Bool)} {r time : E → ℕ}
    (hH : 2 ≤ H) (hq : 1 ≤ q) (inj : Function.Injective time)
    (edges : LocalEdges r time G) (few : Few r time H q) :
    HasPathwidthAtMost G (90*H*(q+2)) := by
  apply sweep_bags hH inj edges few
  calc
    4*(H+2)*(3*q+5) ≤ (10*H)*(9*q) := Nat.mul_le_mul (by omega) (by omega)
    _ = 90*H*q := by ring
    _ ≤ 90*H*(q+2) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 90*H*(q+2)+1 := Nat.le_succ _

end BDR.Layout

