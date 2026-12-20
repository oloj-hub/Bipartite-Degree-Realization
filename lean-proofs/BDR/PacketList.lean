import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Listing the allocations of a block

The ground set B consists of the input occurrences in the block.
Taking an initial segment at each grade avoids counting permutations
of equal entries. The same argument works for any prefix of B.
-/

open Finset
namespace BDR.Sharp

variable {n : ℕ} {d : Fin n → ℕ} {A B R : Finset (Fin n)}

/-- Four times the ceiling of log₂(n + 2). -/
def packetLimit (n : ℕ) : ℕ := 4 * (Nat.log 2 (n + 1) + 1)

/-- Active indices in t give the pairs in order. The first member
belongs to R, the second to the other side. Either grade may be larger. -/
def HasSmallPacket (d : Fin n → ℕ) (B R : Finset (Fin n)) : Prop :=
  ∃ (t : Finset (Fin (packetLimit n))) (x y : Fin (packetLimit n) → Fin n),
    t.Nonempty ∧
    (∀ i ∈ t, x i ∈ B ∧ x i ∈ R ∧ y i ∈ B ∧ y i ∉ R ∧ d (x i) ≠ d (y i)) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j →
      max (d (x i)) (d (y i)) < min (d (x j)) (d (y j))) ∧
    ∑ i ∈ t, d (x i) = ∑ i ∈ t, d (y i)

instance (d : Fin n → ℕ) (B R : Finset (Fin n)) : Decidable (HasSmallPacket d B R) := by
  unfold HasSmallPacket
  infer_instance

/-- At each grade, the copies assigned to R form an initial segment. -/
def Listed (d : Fin n → ℕ) (B R : Finset (Fin n)) : Prop :=
  R ⊆ B ∧ (∀ i ∈ B, ∀ j ∈ R, d i = d j → i < j → i ∈ R) ∧ ¬ HasSmallPacket d B R

instance (d : Fin n → ℕ) (B R : Finset (Fin n)) : Decidable (Listed d B R) := by
  unfold Listed
  infer_instance

theorem Listed.restrict (h : Listed d B R) (hA : A ⊆ B) : Listed d A (R ∩ A) := by
  refine ⟨inter_subset_right, ?_, ?_⟩
  · intro i hi j hj hij lt
    exact mem_inter.mpr ⟨h.2.1 i (hA hi) j (mem_inter.mp hj).1 hij lt, hi⟩
  · rintro ⟨t,x,y,ne,side,sep,eq⟩
    refine h.2.2 ⟨t,x,y,ne,?_,sep,eq⟩
    intro i hi
    obtain ⟨hx,hr,hy,hs,hd⟩ := side i hi
    exact ⟨hA hx, (mem_inter.mp hr).1, hA hy, fun hy' => hs (mem_inter.mpr ⟨hy', hy⟩), hd⟩

/-- Try the two possible sides for one more occurrence. -/
def extendAllocations (d : Fin n → ℕ) (B : Finset (Fin n)) (i : Fin n)
    (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (F ∪ F.image (insert i)).filter (Listed d (insert i B))

private theorem listed_empty_iff : Listed d ∅ R ↔ R = ∅ := by
  constructor
  · exact fun h => subset_empty.mp h.1
  · rintro rfl
    refine ⟨Subset.rfl, by simp, ?_⟩
    rintro ⟨t,x,y,⟨i,hi⟩,side,_⟩
    exact notMem_empty _ (side i hi).1

private theorem mem_extendAllocations (i : Fin n) {F : Finset (Finset (Fin n))}
    (spec : ∀ U, U ∈ F ↔ Listed d B U) :
    R ∈ extendAllocations d B i F ↔ Listed d (insert i B) R := by
  rw [extendAllocations, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have h' := (spec _).mpr (h.restrict (subset_insert i B))
  rw [mem_union]
  by_cases hi : i ∈ R
  · right
    refine mem_image.mpr ⟨_, h', ?_⟩
    ext j
    have hj : j ∈ R → j = i ∨ j ∈ B := fun hj => mem_insert.mp (h.1 hj)
    simp only [mem_insert, mem_inter]
    grind
  · left
    have sub : R ⊆ B := fun j hj => (mem_insert.mp (h.1 hj)).resolve_left (by
      rintro rfl; contradiction)
    rwa [inter_eq_left.mpr sub] at h'

/-- Build the list one occurrence at a time. The two candidates from
each surviving prefix are the only ones presented to the packet test. -/
def buildAllocations (d : Fin n → ℕ) : List (Fin n) → Finset (Finset (Fin n))
  | [] => {∅}
  | i :: tail => extendAllocations d tail.toFinset i (buildAllocations d tail)

theorem mem_buildAllocations (xs : List (Fin n)) :
    R ∈ buildAllocations d xs ↔ Listed d xs.toFinset R := by
  induction xs generalizing R with
  | nil => rw [buildAllocations, List.toFinset_nil, mem_singleton, listed_empty_iff]
  | cons i tail ih =>
    rw [buildAllocations, List.toFinset_cons]
    exact mem_extendAllocations i (fun _ => ih)

def allocations (d : Fin n → ℕ) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  buildAllocations d (B.sort (· ≤ ·))

@[simp] theorem mem_allocations : R ∈ allocations d B ↔ Listed d B R := by
  rw [allocations, mem_buildAllocations, sort_toFinset]

theorem allocations_empty (d : Fin n → ℕ) : allocations d ∅ = {∅} := by
  ext R
  rw [mem_allocations, listed_empty_iff, mem_singleton]

theorem allocations_insert (d : Fin n → ℕ) (B : Finset (Fin n)) (i : Fin n) :
    allocations d (insert i B) = extendAllocations d B i (allocations d B) := by
  ext R
  rw [mem_allocations, mem_extendAllocations i (fun _ => mem_allocations)]

private theorem choices_many (n : ℕ) : packetLimit n * n + 1 < 2 ^ packetLimit n := by
  let m := Nat.log 2 (n + 1) + 1
  have hm : 0 < m := Nat.succ_pos _
  have hn : n + 1 < 2 ^ m := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mp (by omega)
  have h : 4 * m ≤ 2 ^ (3 * m) := by
    calc
      _ ≤ 2^2 * 2^m := Nat.mul_le_mul_left 4 Nat.lt_two_pow_self.le
      _ = 2 ^ (2 + m) := (Nat.pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  change 4 * m * n + 1 < 2 ^ (4 * m)
  calc
    _ ≤ 4 * m * (n+1) := by rw [Nat.mul_succ (4*m) n]; omega
    _ < 4 * m * 2^m := Nat.mul_lt_mul_of_pos_left hn (by omega)
    _ ≤ 2^(3*m) * 2^m := Nat.mul_le_mul_right _ h
    _ = _ := by rw [← Nat.pow_add, show 3*m + m = 4*m by omega]

private theorem shattered_injective {C : Finset (Fin n)}
    (hs : (allocations d B).Shatters C) : Set.InjOn d C := by
  obtain ⟨U, hu, hc⟩ := hs.exists_superset
  have sub : C ⊆ B := hc.trans (mem_allocations.mp hu).1
  have nok (i j : Fin n) (hi : i ∈ C) (hj : j ∈ C) (eq : d i = d j) (lt : i < j) : False := by
    obtain ⟨V, hv, sing⟩ := hs.exists_inter_eq_singleton hj
    have jv : j ∈ V := (mem_inter.mp (sing.symm ▸ mem_singleton_self j : j ∈ C ∩ V)).2
    have iv := (mem_allocations.mp hv).2.1 i (sub hi) j jv eq lt
    exact lt.ne (mem_singleton.mp (sing ▸ (mem_inter.mpr ⟨hi,iv⟩ : i ∈ C ∩ V)))
  intro i hi j hj eq
  exact le_antisymm (le_of_not_gt (nok j i hj hi eq.symm)) (le_of_not_gt (nok i j hi hj eq))

/-- Sort a shattered set by grade and pair its consecutive positions. -/
private theorem ordered_pairs {C : Finset (Fin n)}
    (hs : (allocations d B).Shatters C) (hc : 2 * packetLimit n ≤ C.card) :
    ∃ a b : Fin (packetLimit n) → Fin n,
      (∀ i, a i ∈ C ∧ b i ∈ C ∧ d (a i) < d (b i)) ∧
      (∀ i j, i < j → d (b i) < d (a j)) := by
  let D := C.image d
  have hD : D.card = C.card := card_image_of_injOn (shattered_injective hs)
  let f := D.orderEmbOfFin hD
  have lifts (i : Fin C.card) : ∃ x ∈ C, d x = f i :=
    mem_image.mp (D.orderEmbOfFin_mem hD i)
  choose g hg he using lifts
  let p : Fin (packetLimit n) → Fin C.card := fun i => ⟨2*i.val, by omega⟩
  let q : Fin (packetLimit n) → Fin C.card := fun i => ⟨2*i.val+1, by omega⟩
  refine ⟨fun i => g (p i), fun i => g (q i), fun i => ⟨hg _, hg _, ?_⟩, ?_⟩
  · rw [he, he]
    exact f.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self _))
  · intro i j hij
    rw [he, he]
    apply f.strictMono
    change 2*i.val+1 < 2*j.val
    omega

/-- At least two choices of one member per pair give the same sum.
Retain precisely the indices where the choices disagree. -/
private theorem equal_choices (hd : ∀ i, d i < n) (a b : Fin (packetLimit n) → Fin n) :
    ∃ (t : Finset (Fin (packetLimit n))) (x y : Fin (packetLimit n) → Fin n),
      t.Nonempty ∧
      (∀ i ∈ t, (x i = a i ∧ y i = b i) ∨ (x i = b i ∧ y i = a i)) ∧
      ∑ i ∈ t, d (x i) = ∑ i ∈ t, d (y i) := by
  let h := packetLimit n
  let pick (s : Fin h → Bool) (i : Fin h) := if s i then a i else b i
  have small (s : Fin h → Bool) : ∑ i, d (pick s i) < h*n+1 := by
    apply Nat.lt_succ_of_le
    simpa only [card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using
      sum_le_card_nsmul univ (fun i => d (pick s i)) n (fun i _ => (hd _).le)
  let value (s : Fin h → Bool) : Fin (h*n+1) := ⟨_, small s⟩
  have count : Fintype.card (Fin (h*n+1)) < Fintype.card (Fin h → Bool) := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using choices_many n
  obtain ⟨u,v,huv,hs⟩ := Fintype.exists_ne_map_eq_of_card_lt value count
  let t := univ.filter fun i => u i ≠ v i
  refine ⟨t, pick u, pick v, ?_, ?_, ?_⟩
  · by_contra he
    exact huv (funext fun i => by_contra fun hnv => he ⟨i, mem_filter.mpr ⟨mem_univ _, hnv⟩⟩)
  · intro i hi
    have hne := (mem_filter.mp hi).2
    cases hu : u i <;> cases hv : v i <;> simp [hu, hv, pick] at hne ⊢
  · have eq : ∑ i, d (pick u i) = ∑ i, d (pick v i) := congrArg Fin.val hs
    have same : ∑ i ∈ tᶜ, d (pick u i) = ∑ i ∈ tᶜ, d (pick v i) := by
      refine sum_congr rfl fun i hi => ?_
      have he : u i = v i := by simpa [t] using hi
      simp only [pick, he]
    rw [← sum_add_sum_compl t (fun i => d (pick u i)),
        ← sum_add_sum_compl t (fun i => d (pick v i)), same] at eq
    exact Nat.add_right_cancel eq

/-- No set of twice the packet limit can be shattered. Otherwise a
pair of equal-sum choices could be assigned to opposite sides. -/
theorem shattered_card_lt (hd : ∀ i, d i < n) {C : Finset (Fin n)}
    (hs : (allocations d B).Shatters C) : C.card < 2 * packetLimit n := by
  by_contra! hc
  obtain ⟨a,b,pairs,lt⟩ := ordered_pairs hs hc
  obtain ⟨t,x,y,ne,opposite,eq⟩ := equal_choices hd a b
  have members (i) (hi : i ∈ t) : x i ∈ C ∧ y i ∈ C ∧ d (x i) ≠ d (y i) ∧
      min (d (x i)) (d (y i)) = d (a i) ∧ max (d (x i)) (d (y i)) = d (b i) := by
    obtain ⟨ha,hb,hab⟩ := pairs i
    rcases opposite i hi with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [hx,hy]
      exact ⟨ha,hb,hab.ne,min_eq_left hab.le,max_eq_right hab.le⟩
    · rw [hx,hy]
      exact ⟨hb,ha,hab.ne.symm,min_eq_right hab.le,max_eq_left hab.le⟩
  have sep (i) (hi : i ∈ t) (j) (hj : j ∈ t) (hij : i < j) :
      max (d (x i)) (d (y i)) < min (d (x j)) (d (y j)) := by
    rw [(members i hi).2.2.2.2, (members j hj).2.2.2.1]
    exact lt i j hij
  have disj (i) (hi : i ∈ t) : y i ∉ t.image x := by
    intro hy
    obtain ⟨j,hj,e⟩ := mem_image.mp hy
    rcases lt_trichotomy i j with h|h|h
    · have := sep i hi j hj h
      rw [e] at this
      omega
    · subst j
      exact (members i hi).2.2.1 (congrArg d e)
    · have := sep j hj i hi h
      rw [e] at this
      omega
  have sub : t.image x ⊆ C := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (members j hj).1
  obtain ⟨U,hu,subB⟩ := hs.exists_superset
  have cb : C ⊆ B := subB.trans (mem_allocations.mp hu).1
  obtain ⟨R,hr,choice⟩ := hs sub
  refine (mem_allocations.mp hr).2.2 ⟨t,x,y,ne,?_,sep,eq⟩
  intro i hi
  obtain ⟨hx,hy,hne,_⟩ := members i hi
  have picked : x i ∈ C ∩ R := choice.symm ▸ mem_image_of_mem x hi
  refine ⟨cb hx, (mem_inter.mp picked).2, cb hy, ?_, hne⟩
  intro h
  exact disj i hi (choice ▸ (mem_inter.mpr ⟨hy,h⟩ : y i ∈ C ∩ R))

theorem packetLimit_le (hn : 2 ≤ n) : packetLimit n ≤ 8 * (Nat.log 2 n + 1) := by
  have hp : n < 2 ^ (Nat.log 2 n + 1) :=
    (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mp (Nat.lt_succ_self _)
  have ht : Nat.log 2 (n+1) < Nat.log 2 n + 1 + 1 := by
    apply (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr
    rw [Nat.pow_succ _ (Nat.log 2 n + 1)]
    omega
  unfold packetLimit
  omega

/-- Sauer-Shelah on the family of canonical allocations gives a uniform
bound for every block and every prefix formed while listing it. -/
theorem allocations_card_le (B : Finset (Fin n)) (hn : 2 ≤ n) (hd : ∀ i, d i < n) :
    (allocations d B).card ≤ n ^ (32 * (Nat.log 2 n + 1)) := by
  let F := allocations d B
  have hv : F.vcDim ≤ 2 * packetLimit n := by
    unfold vcDim
    apply Finset.sup_le
    intro C hc
    exact (shattered_card_lt hd (mem_shatterer.mp hc)).le
  have hp : 0 < n := by omega
  have hi : F.vcDim + 1 ≤ n ^ F.vcDim := Nat.lt_pow_self hn
  apply (card_le_card_shatterer F).trans
  apply card_shatterer_le_sum_vcDim.trans
  simp only [Fintype.card_fin]
  calc
    _ ≤ (Iic F.vcDim).card • (n ^ F.vcDim) :=
      sum_le_card_nsmul _ _ _ fun k hk =>
        (Nat.choose_le_pow n k).trans (Nat.pow_le_pow_right hp (mem_Iic.mp hk))
    _ ≤ n ^ F.vcDim * n ^ F.vcDim := by
      rw [Nat.card_Iic, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ hi
    _ ≤ _ := by
      rw [← Nat.pow_add]
      have := packetLimit_le hn
      exact Nat.pow_le_pow_right hp (by omega)

/-- At most this many triples (t, x, y) are tested per candidate. -/
theorem packet_trials_le (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (Finset (Fin (packetLimit n)) × (Fin (packetLimit n) → Fin n) ×
      (Fin (packetLimit n) → Fin n)) ≤ n ^ (24 * (Nat.log 2 n + 1)) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn (packetLimit n))).trans
  rw [← Nat.pow_add, ← Nat.pow_add]
  have h := packetLimit_le hn
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- The same bound for every recursive call of the actual enumeration. -/
theorem buildAllocations_card_le (xs : List (Fin n)) (hn : 2 ≤ n) (hd : ∀ i, d i < n) :
    (buildAllocations d xs).card ≤ n ^ (32 * (Nat.log 2 n + 1)) := by
  have h : buildAllocations d xs = allocations d xs.toFinset := by
    ext R
    rw [mem_buildAllocations, mem_allocations]
  rw [h]
  exact allocations_card_le _ hn hd

end BDR.Sharp
