import BDR.GridSignEntries
import BDR.GridTable

/-!
# The terminal hypotheses for the determinant tests

The correction panel supplies two lists of opposite sign. A second
terminal, when used, contributes two alternatives per triple. Their
total costs fit on incident edges, including all alternatives.
-/

namespace BDR.Sharp
open Finset

variable {n H q T a i m X Y Z W B : ℕ} {G : MarkedGrid n H q}
variable {U F : Type*} {row lo hi : U → ℕ} {v w : U}

/-- Data needed from one panel for the signed entries. -/
def PanelSigns (G : MarkedGrid n H q) (row lo hi : U → ℕ) (v : U) (T Z Y : ℕ) : Prop :=
  ∃ I : ColInterval, lo v ≤ G.mark (row v) I.left ∧ G.mark (row v) I.right ≤ hi v ∧
    (G.restrictStock (row v) I).Signs (2*T+Z) Y

/-- Data needed for close pairs at the other terminal. -/
def PanelTriples (G : MarkedGrid n H q) (row lo hi : U → ℕ) (v : U) (T Y X W : ℕ) : Prop :=
  ∃ I : ColInterval, lo v ≤ G.mark (row v) I.left ∧ G.mark (row v) I.right ≤ hi v ∧
    (G.restrictStock (row v) I).LocalTriples (2*T+Y) X W

theorem Representative.panel_signs (R : Representative G T a)
    (ht : 1 ≤ T) (hq : 2^(3000*T) ≤ q) (hi' : i < T^5)
    (rv : row v = i+1) (lv : lo v = R.panelLo i) (hv : hi v = R.panelHi i)
    (hm : m ≤ T^3+1) (hy : Y ≤ T^3+1) (need : Z ≤ m + 2*T)
    (one : (G.restrictStock (i+1) (R.panelInterval R.b)).Signs m Y) :
    PanelSigns G row lo hi v T Z Y := by
  unfold PanelSigns
  rw [rv,lv,hv]
  exact ⟨R.panel, le_rfl, le_rfl, R.repeat_signs ht hq hi' hm hy need one⟩

theorem Representative.panel_triples (R : Representative G T a)
    (ht : 1 ≤ T) (hq : 2^(3000*T) ≤ q) (hi' : i < T^5)
    (rv : row v = i+1) (lv : lo v = R.panelLo i) (hv : hi v = R.panelHi i)
    (hm : m ≤ T^3+1) (hx : X ≤ T^3+1) (hw : W ≤ T^3+1) (need : Y ≤ m + 2*T)
    (one : (G.restrictStock (i+1) (R.panelInterval R.b)).Triples m X W) :
    PanelTriples G row lo hi v T Y X W := by
  unfold PanelTriples
  rw [rv,lv,hv]
  exact ⟨R.panel, le_rfl, le_rfl, R.repeat_triples ht hq hi' hm hx hw need one⟩

variable [Fintype U] [Fintype F] [DecidableEq U]
  {L R : F → U} {p : U → ℕ} {κ : F → ℝ} {σ : U → ℤ} {P : ℝ} {d : F}

omit [DecidableEq U] in
theorem GridTreeData.incident_edge (tree : GridTreeData L R p κ B P d σ) (u : U) :
    ∃ j, (L j = u ∨ R j = u) ∧ 0 ≤ κ j := by
  have root : ∃ j, L j = tree.root := by
    by_contra! none
    have same := tree.forward (fun u => u = tree.root) rfl
      (fun j h => (none j h).elim) (L d)
    exact none d same
  obtain ⟨j,hj⟩ := root
  exact tree.forward (fun v => ∃ j, (L j = v ∨ R j = v) ∧ 0 ≤ κ j)
    ⟨j,Or.inl hj,(tree.cap_pos j).le⟩ (fun k _ => ⟨k, Or.inr rfl,(tree.cap_pos k).le⟩) u

omit [DecidableEq U] in
theorem GridTreeData.entering (tree : GridTreeData L R p κ B P d σ)
    (ne : w ≠ tree.root) : ∃ j, R j = w := by
  have h := tree.forward (fun u => u = tree.root ∨ ∃ j, R j = u)
    (.inl rfl) (fun j _ => .inr ⟨j,rfl⟩) w
  exact h.resolve_left ne

omit [Fintype U] [Fintype F] [DecidableEq U] in
theorem root_scale_bound (big : 2 ≤ (B : ℝ)) (pos : 0 < P)
    (small : (2 : ℝ)^Y ≤ P/(B : ℝ)^410) :
    (2 : ℝ)^Y ≤ P/(B : ℝ)^400 ∧ (2 : ℝ)^Y ≤ P := by
  have bp : 1 ≤ (B : ℝ) := by linarith
  have top := small.trans (div_le_div_of_nonneg_left pos.le
    (by positivity) (pow_le_pow_right₀ bp (by decide : 400 ≤ 410)))
  exact ⟨top, top.trans (div_le_self pos.le (one_le_pow₀ bp))⟩

theorem PanelSigns.entries (s : PanelSigns G row lo hi v T Z Y)
    (tree : GridTreeData L R p κ B P d σ) (base : (2 : ℝ)^T ≤ B)
    (count : (2 : ℝ)^Z ≤ P/(B : ℝ)^410) (size : (2 : ℝ)^Y ≤ P/(B : ℝ)^410) :
    ∃ E : TerminalEntries G row lo hi (Bool × Fin (2^(2*T+Z))),
      (∀ j, E.group j = if j.1 then 0 else 1) ∧ (∀ j, E.vertex j = v) ∧
      E.Paid L R κ B ∧ SignEntries E.vertex E.value v ((2 : ℝ)^Y) (2^(2*T+Z)) := by
  obtain ⟨I,hl,hh,both⟩ := s
  have valid : row v < H := by
    obtain ⟨x,y,hx,hy,ok⟩ := both true
    exact (mem_filter.mp (ok ⟨0,Nat.pow_pos (by decide)⟩).1).2.1
  obtain ⟨E,cls,vertex,bound,signs⟩ := sign_entries valid hl hh both
  have big : 2 ≤ (B : ℝ) := by have := tree.big; linarith
  obtain ⟨j,hj,_⟩ := tree.incident_edge v
  refine ⟨E,cls,vertex,E.paid_of_bound vertex bound big base count
    (root_scale_bound big tree.pos size).2 tree.pos.le ⟨j,hj,?_⟩ tree.incident_edge,signs⟩
  rw [div_le_iff₀ (by positivity), mul_comm (κ j), ← sq]
  exact tree.hcap j

theorem terminal_pair (s : PanelSigns G row lo hi v T X Y)
    (tr : PanelTriples G row lo hi w T Y X W) (ne : v ≠ w)
    (tree : GridTreeData L R p κ B P d σ) (base : (2 : ℝ)^T ≤ B)
    (hx : (2 : ℝ)^X ≤ P/(B : ℝ)^410) (hy : (2 : ℝ)^Y ≤ P/(B : ℝ)^410)
    (hw : 2^W ≤ p w) (incoming : ∃ j, R j = w) :
    ∃ E : TerminalEntries G row lo hi ((Bool × Fin (2^(2*T+X))) ⊕ (Bool × Fin (2^(2*T+Y)))),
      E.Paid L R κ B ∧ SignEntries E.vertex E.value v ((2 : ℝ)^Y) (2^(2*T+X)) ∧
      PairEntries E.vertex E.value ((2 : ℝ)^X) (2^(2*T+Y)) := by
  obtain ⟨E,cls,ev,pay,signs⟩ := s.entries tree base hx hy
  obtain ⟨I,hl,hh,triples⟩ := tr
  obtain ⟨D,grp,dv,bound,pairs⟩ := triple_entries hl hh triples
  have diff (j k) : E.group j ≠ D.group k := by
    rw [cls,grp]
    split <;> split <;> decide
  refine ⟨E.merge D diff, E.merge_paid D diff ev dv ne pay ?_,
    E.merge_signs D diff signs, E.merge_pairs D diff pairs⟩
  obtain ⟨k,hk⟩ := incoming
  have big : 2 ≤ (B : ℝ) := by have := tree.big; linarith
  refine D.paid_of_bound dv bound big base hy (by exact_mod_cast hw : (2 : ℝ)^W ≤ p w)
    (Nat.cast_nonneg _) ⟨k,.inr hk,?_⟩ tree.incident_edge
  rw [div_le_iff₀ (by positivity), mul_comm (κ k), ← hk]
  exact tree.cap k

end BDR.Sharp
