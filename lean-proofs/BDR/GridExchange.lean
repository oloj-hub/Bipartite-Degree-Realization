import BDR.GridExclusion
import BDR.GridAnchor
import BDR.GridDifferences

/-!
# Integer exchange on a tree

The inputs separate the full tree from the path suffix. Edges point
away from the terminal vertex of the path. Two traversal rules express
the connectivity and the return along the high-capacity part of the
path. No assumption about gcds of gains is needed. If the gcd at a
low-loss edge is large enough, its lcm already yields an exchange.

B denotes the parameter R from the appendix. A is the lower bound P
on the full tree, or Q on the suffix. All edge capacities are real
bounds. The resulting exchange has integer amounts and repetition counts.
-/

namespace BDR.Sharp

open Finset

variable {U F U' F' : Type*} [Fintype U] [Fintype F] [Fintype U'] [Fintype F']

/-- Data for the rounding argument before excluding a trade on a single edge. -/
structure GridSetup (L R : F → U) (p : U → ℕ) (κ : F → ℝ) (B A : ℝ)
    (d : F) (σ : U → ℤ) where
  root : U
  big : 64 ≤ B
  pos : 0 < A
  gain : ∀ u, 0 < p u
  cap : ∀ i, A * p (R i) ≤ B * κ i
  loss : (p (L d) : ℝ) * p (R d) ≤ B * κ d
  forward : ∀ P : U → Prop, P root → (∀ i, P (L i) → P (R i)) → ∀ u, P u
  back : ∀ P : U → ℕ → Prop, P (L d) 0 →
    (∀ i j, A * p root ≤ κ i → P (R i) j → P (L i) (j+1)) →
    ∃ j : ℕ, (j : ℝ) ≤ B ∧ P root j
  sg : ∀ u, σ u = 1 ∨ σ u = -1
  opp : ∀ i, σ (R i) = -σ (L i)
  ha : B^100 ≤ A
  hcap : ∀ i, A^2 ≤ B * κ i
  hf : (Fintype.card F : ℝ) ≤ B
  hu : Fintype.card U ≤ Fintype.card F + 1
  hmax : ∀ u, p u ≤ 2 ^ ⌈B⌉₊

variable {L R : F → U} {p N : U → ℕ} {κ : F → ℝ} {d : F} {σ : U → ℤ}
  {L' R' : F' → U'} {p' : U' → ℕ} {κ' : F' → ℝ} {d' : F'} {σ' : U' → ℤ}
  {B A C P Q D₀ X : ℝ} {o : U} {v : U'} {available : (U → ℤ) → (U → ℝ) → Prop}

theorem GridSetup.ne (D : GridSetup L R p κ B A d σ) (i : F) : L i ≠ R i := by
  intro h
  have e := D.opp i
  rw [← h] at e
  have := D.sg (L i)
  omega

omit [Fintype U] in
/-- Every vertex belongs to an edge, since the tree contains d. -/
theorem TreeSpan.incident (T : TreeSpan L R p κ B A d) (u : U) :
    ∃ i, L i = u ∨ R i = u := by
  apply T.connected (L d) u (fun v => ∃ i, L i = v ∨ R i = v) ⟨d,.inl rfl⟩
  intro i _
  exact ⟨fun _ => ⟨i,.inr rfl⟩, fun _ => ⟨i,.inl rfl⟩⟩

variable [DecidableEq U]

def GridSetup.tree (D : GridSetup L R p κ B A d σ)
    (s : GridSupplyBounds L R p N κ) (no : ¬ GridTrade L R p N B (fun _ => 0) (fun _ => 0)) :
    GridTreeData L R p κ B A d σ :=
  ⟨⟨D.root,D.big,D.pos,D.gain,D.cap,D.loss,
    grid_gcd_lt s no D.gain d (D.ne _) (by linarith [D.big]) D.loss,
    D.forward,D.back⟩,D.sg,D.opp,D.ha,D.hcap,D.hf,D.hu,D.hmax⟩

/-- Common inputs of the two integer exchange statements. The path
is represented by its edges and the two connections needed for the
variation estimate. The supplies apply to the full tree. -/
structure GridProblem (S : GridSuffix L R p κ d σ L' R' p' κ' d' σ')
    (N : U → ℕ) (B C P Q D₀ X : ℝ) (o : U) (v : U')
    (available : (U → ℤ) → (U → ℝ) → Prop) where
  full : GridSetup L R p κ B P d σ
  suffix : GridSetup L' R' p' κ' B Q d' σ'
  supply : GridSupplyBounds L R p N κ
  hC : 64 ≤ C
  hCB : C ≤ B
  hD : 1 ≤ D₀
  hDX : D₀ ≤ X
  hP : B^100*X ≤ P
  hPQ : P ≤ Q
  j : F
  ho : o = L j ∨ o = R j
  hpo : (p o : ℝ) = P
  loss : (p (L j) : ℝ) * p (R j) ≤ C * κ j
  w : U
  hw : (p w : ℝ) = Q
  hroot : Q ≤ p full.root
  path : Finset F
  cap : ∀ i ∈ path, B^3 * p full.root ≤ κ i
  root_reach : GridReach L R path full.root w
  vertex_reach : GridReach L R path (S.vertex v) w
  zero : available (fun _ => 0) (fun _ => 0)
  cost : ∀ e b, available e b → ∀ u, |(e u : ℝ)| ≤ b u
  sequences : GridSequences σ (S.vertex v) B D₀ X available

variable {S : GridSuffix L R p κ d σ L' R' p' κ' d' σ'}

/-- Lemma C. Failure of every available correction yields a phase
obstruction at the anchor and at the vertex of the two sequences. -/
theorem GridProblem.failure (H : GridProblem S N B C P Q D₀ X o v available)
    (none : ∀ e b, available e b → ¬ GridTrade L R p N B e b) :
    ∃ θ, GridFailure L R p κ σ B C P Q D₀ o (S.vertex v) available θ := by
  classical
  have no := none _ _ H.zero
  let T := H.full.tree H.supply no
  have no' : ¬ GridTrade L' R' p' (fun u => N (S.vertex u)) B (fun _ => 0) (fun _ => 0) :=
    fun h => no (S.lift_trade _ _ (fun _ _ => ⟨rfl,rfl⟩) h)
  let T' := H.suffix.tree (S.supply H.supply) no'
  obtain ⟨θ,α,m,G⟩ := grid_direction T H.supply no
  have ex := S.excluded T' G H.supply H.hD H.hDX H.hP H.hPQ v
    (T'.toTreeSpan.incident v) H.sequences H.cost none
  have hc : 0 < C := by linarith [H.hC]
  have hgc := grid_gcd_lt H.supply no T.gain H.j (H.full.ne H.j) hc H.loss
  have hp := (pow_le_pow_right₀ (by linarith [T.big] : 1 ≤ B) (by decide : 8 ≤ 100)).trans T.ha
  obtain ⟨hm,hm',upper,lower⟩ := G.toGridGenerator.anchor T.toTreeSpan G.toGridNormalized
    T.sg hp hc H.hCB H.hD H.ho H.hpo H.loss hgc H.hw H.hroot
    (T.path_variation G H.root_reach H.cap) (T.path_variation G H.vertex_reach H.cap)
    (T.variation G (S.vertex v) (L H.j)) ex
  refine ⟨θ, ?_, G.dual.1, (fun u => T.variation G u o), upper, lower, ex, ?_⟩
  · apply lt_of_le_of_lt _ hgc
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (T.gain (L H.j)))
      (Nat.dvd_gcd (gcd_dvd (mem_univ _)) (gcd_dvd (mem_univ _)) :
        univ.gcd p ∣ Nat.gcd (p (L H.j)) (p (R H.j)))
  · intro e b ha div η target hη hη' cost
    exact none e b ha (phase_trade T H.supply hc hm hm'.le hη hη' (H.cost _ _ ha) cost
      (G.compatible T div target))

/-- Lemma B. The additional family prevents the obstruction, so one
available correction admits an integral exchange. -/
theorem GridProblem.exchange (H : GridProblem S N B C P Q D₀ X o v available)
    (differences : GridDifferences σ C D₀ X available) :
    ∃ e b, available e b ∧ GridTrade L R p N B e b := by
  by_contra! none
  obtain ⟨θ,fail⟩ := H.failure none
  let T := H.full.tree H.supply (none _ _ H.zero)
  exact fail.contradiction differences T H.hC H.hCB H.hD H.hDX H.hP H.hpo H.hPQ
    T.toTreeSpan.incident

end BDR.Sharp
