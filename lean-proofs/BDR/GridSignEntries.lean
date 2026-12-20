import BDR.GridEntries
import BDR.GridRepeat

/-!
# The sign terminal and the two-terminal family

Two signs contribute one list each. The alternatives of the triples
give two more lists at a different vertex. Combining them preserves
the witnesses for both determinant tests.
-/

namespace BDR.Sharp
open Finset

variable {n H q m Y T a : ℕ} {G : MarkedGrid n H q} {I J U : Type*}
  {row lo hi : U → ℕ} {v : U}

/-- The positive entries and negative entries use two separate groups. -/
theorem sign_entries {A : ColInterval} (rowok : row v < H)
    (hl : lo v ≤ G.mark (row v) A.left) (hh : G.mark (row v) A.right ≤ hi v)
    (both : (G.restrictStock (row v) A).Signs m Y) :
    ∃ E : TerminalEntries G row lo hi (Bool × Fin (2^m)),
      (∀ j, E.group j = if j.1 then 0 else 1) ∧ (∀ j, E.vertex j = v) ∧
      (∀ j, |(E.value j : ℝ)| ≤ (2 : ℝ)^Y) ∧
      SignEntries E.vertex E.value v ((2 : ℝ)^Y) (2^m) := by
  obtain ⟨p⟩ := MarkedGrid.signList rowok hl hh both (Or.inl rfl : (1 : ℤ) = 1 ∨ 1 = -1)
  obtain ⟨r⟩ := MarkedGrid.signList rowok hl hh both (Or.inr rfl : (-1 : ℤ) = 1 ∨ -1 = -1)
  let E : TerminalEntries G row lo hi (Bool × Fin (2^m)) :=
    { vertex := fun _ => v
      value := fun j => if j.1 then (p.value j.2 : ℤ) else -(r.value j.2 : ℤ)
      piece := fun j => if j.1 then p.piece j.2 else r.piece j.2
      valid := by
        rintro ⟨b,j⟩
        cases b
        · simpa using r.valid j
        · simpa using p.valid j
      small := by
        rintro ⟨b,j⟩
        cases b
        · exact r.small j
        · exact p.small j
      group := fun j => if j.1 then 0 else 1
      separate := by
        rintro ⟨b,j⟩ ⟨c,k⟩ h ne
        cases b <;> cases c
        · exact r.disjoint j k (fun eq => ne (by rw [eq]))
        · simp at h
        · simp at h
        · exact p.disjoint j k (fun eq => ne (by rw [eq])) }
  have bound (j) : |(E.value j : ℝ)| ≤ (2 : ℝ)^Y := by
    rcases j with ⟨b,j⟩
    cases b
    · simpa [E] using (show (r.value j : ℝ) ≤ (2 : ℝ)^Y by exact_mod_cast r.cap j)
    · simpa [E] using (show (p.value j : ℝ) ≤ (2 : ℝ)^Y by exact_mod_cast p.cap j)
  let f (b : Bool) : Fin (2^m) ↪ Bool × Fin (2^m) :=
    ⟨fun j => (b,j),fun _ _ eq => (Prod.mk.inj eq).2⟩
  refine ⟨E,fun _ => rfl,fun _ => rfl,bound,f true,f false,
    fun j => ⟨rfl,rfl,?_,?_,bound _,bound _⟩⟩
  · simpa [E,f] using p.pos j
  · simpa [E,f] using r.pos j

namespace TerminalEntries

variable (E : TerminalEntries G row lo hi I) (F : TerminalEntries G row lo hi J)

/-- The four groups give the same conflict-degree bound for the union. -/
def merge (diff : ∀ i j, E.group i ≠ F.group j) : TerminalEntries G row lo hi (I ⊕ J) where
  vertex := Sum.elim E.vertex F.vertex
  value := Sum.elim E.value F.value
  piece := Sum.elim E.piece F.piece
  valid := by
    rintro (i|j)
    · exact E.valid i
    · exact F.valid j
  small := by
    rintro (i|j)
    · exact E.small i
    · exact F.small j
  group := Sum.elim E.group F.group
  separate := by
    rintro (i|j) (k|l) eq ne
    · exact E.separate i k eq (fun e => ne (by rw [e]))
    · exact (diff i l eq).elim
    · exact (diff k j eq.symm).elim
    · exact F.separate j l eq (fun e => ne (by rw [e]))

variable {N : ℕ} {X : ℝ}

theorem merge_signs (diff : ∀ i j, E.group i ≠ F.group j)
    (signs : SignEntries E.vertex E.value v X N) :
    SignEntries (E.merge F diff).vertex (E.merge F diff).value v X N := by
  obtain ⟨f,g,ok⟩ := signs
  let add : I ↪ I ⊕ J := ⟨Sum.inl, Sum.inl_injective⟩
  exact ⟨f.trans add,g.trans add,ok⟩

theorem merge_pairs (diff : ∀ i j, E.group i ≠ F.group j)
    (pairs : PairEntries F.vertex F.value X N) :
    PairEntries (E.merge F diff).vertex (E.merge F diff).value X N := by
  obtain ⟨f,g,ok⟩ := pairs
  let add : J ↪ I ⊕ J := ⟨Sum.inr, Sum.inr_injective⟩
  exact ⟨f.trans add,g.trans add,ok⟩

variable [Fintype I] [Fintype J] [DecidableEq U]

noncomputable def total (u : U) : ℝ :=
  ∑ j with E.vertex j = u, |(E.value j : ℝ)|

theorem merge_total (diff : ∀ i j, E.group i ≠ F.group j) (u : U) :
    (E.merge F diff).total u = E.total u + F.total u := by
  simp only [total, sum_filter, Fintype.sum_sum_type, merge, Sum.elim_inl, Sum.elim_inr]

theorem total_zero (vertex : ∀ j, E.vertex j = v) {u : U} (ne : v ≠ u) : E.total u = 0 := by
  simp [total, vertex, ne]

theorem total_bound (bound : ∀ j, |(E.value j : ℝ)| ≤ X) (u : U) :
    E.total u ≤ (Fintype.card I : ℝ) * X := by
  unfold total
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
  simpa only [sum_const, card_univ, nsmul_eq_mul] using sum_le_sum (s := univ) (fun j _ => bound j)

end TerminalEntries

namespace TerminalEntries

variable {F : Type*} [DecidableEq U] {L R : F → U} {κ : F → ℝ}
  {B : ℕ} {Z : ℕ} {P p X : ℝ}

/-- The price of all alternatives is charged, even if incompatible.
One common estimate covers two signs and the two entries per triple. -/
theorem terminal_cost (big : 2 ≤ (B : ℝ)) (base : (2 : ℝ)^T ≤ B)
    (count : (2 : ℝ)^Z ≤ P/(B : ℝ)^410) (size : X ≤ p) (nonneg : 0 ≤ p)
    {k : ℝ} (edge : P*p/(B : ℝ) ≤ k) :
    2 * (2 : ℝ)^(2*T+Z) * X ≤ k/(B : ℝ)^200 := by
  have bp : (0 : ℝ) < B := by linarith
  have room : 2 * (2 : ℝ)^(2*T) ≤ (B : ℝ)^209 := by
    rw [Nat.mul_comm, pow_mul]
    exact (mul_le_mul big (pow_le_pow_left₀ (by positivity) base 2) (by positivity) bp.le).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith : 1 ≤ (B : ℝ)) (by decide))
  rw [pow_add, ← mul_assoc]
  calc
    _ ≤ ((B : ℝ)^209 * (P/(B : ℝ)^410))*p :=
      (mul_le_mul_of_nonneg_left size (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul room count (by positivity) (by positivity)) nonneg)
    _ = (P*p/(B : ℝ))/(B : ℝ)^200 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right edge (by positivity)

/-- The capacity hypothesis expected by the phase calculation. -/
def Paid [Fintype I] (E : TerminalEntries G row lo hi I)
    (L R : F → U) (κ : F → ℝ) (B : ℕ) : Prop :=
  ∀ u, ∃ j, (L j = u ∨ R j = u) ∧ E.total u ≤ κ j/(B : ℝ)^200

theorem paid_of_bound (E : TerminalEntries G row lo hi (Bool × Fin (2^(2*T+Z))))
    (vertex : ∀ j, E.vertex j = v) (bound : ∀ j, |(E.value j : ℝ)| ≤ X)
    (big : 2 ≤ (B : ℝ)) (base : (2 : ℝ)^T ≤ B)
    (count : (2 : ℝ)^Z ≤ P/(B : ℝ)^410) (size : X ≤ p) (nonneg : 0 ≤ p)
    (edge : ∃ j, (L j = v ∨ R j = v) ∧ P*p/(B : ℝ) ≤ κ j)
    (incident : ∀ u, ∃ j, (L j = u ∨ R j = u) ∧ 0 ≤ κ j) :
    E.Paid L R κ B := by
  intro u
  by_cases eq : v = u
  · subst u
    obtain ⟨j,adj,cap⟩ := edge
    refine ⟨j,adj, (E.total_bound bound v).trans ?_⟩
    simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_pow] using terminal_cost big base count size nonneg cap
  · obtain ⟨j,adj,cap⟩ := incident u
    exact ⟨j,adj, (E.total_zero vertex eq).le.trans (div_nonneg cap (by positivity))⟩

theorem merge_paid [Fintype I] [Fintype J]
    (E : TerminalEntries G row lo hi I) (D : TerminalEntries G row lo hi J)
    (diff : ∀ i j, E.group i ≠ D.group j) {w : U}
    (ev : ∀ j, E.vertex j = v) (dv : ∀ j, D.vertex j = w) (ne : v ≠ w)
    (pay : E.Paid L R κ B) (pay' : D.Paid L R κ B) :
    (E.merge D diff).Paid L R κ B := by
  intro u
  rw [merge_total]
  by_cases eq : v = u
  · subst u
    rw [D.total_zero dv ne.symm,add_zero]
    exact pay v
  · rw [E.total_zero ev eq,zero_add]
    exact pay' u

end TerminalEntries

end BDR.Sharp
