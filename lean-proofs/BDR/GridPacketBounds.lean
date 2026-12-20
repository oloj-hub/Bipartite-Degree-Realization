import BDR.GridCorrections

/-! # Choosing the number of reversible gains and the retained bins -/

namespace BDR.Sharp.Packet
open Finset

variable {T Z m ρ : ℕ}

/-- Round the number of pairs per bin down to a power of two. -/
def width (T : ℕ) := 2^(T/10)

theorem width_room (ht : 200 ≤ T) (hm : m ≤ 2*T) :
    2 * (m * width T) < MarkedGrid.repetitionCount T ∧
    2 * (m * width T) ≤ 2^T := by
  have large (x : ℕ) (hx : 20 ≤ x) : 40*(x+1) < 2^x := by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x hx ih => rw [Nat.pow_succ]; omega
  have tiny : 2*m < 2^(T/10) := lt_of_le_of_lt (by omega) (large (T/10) (by omega))
  have h : 2 * (m * width T) < 2^(T/10 + T/10) := by
    rw [← Nat.mul_assoc, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right tiny (Nat.pow_pos (by decide))
  refine ⟨h.trans_le ?_, h.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  rw [MarkedGrid.repetitionCount, Nat.le_nthRoot_iff (by decide), ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem width_many (ht : 200 ≤ T) (hr : 1 ≤ ρ) (hm : 100*ρ ≤ m) :
    2100 * ((2^T)^ρ)^2 < (width T + 1)^m := by
  have heavy := Nat.mul_le_mul_right ρ (show 3*T ≤ (T/10)*100 by omega)
  have enough := Nat.mul_le_mul_left (T/10) hm
  have big := Nat.le_mul_of_pos_right T hr
  calc
    _ ≤ 2^12 * ((2^T)^ρ)^2 := Nat.mul_le_mul_right _ (by decide)
    _ < (2^(T/10))^m := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
      apply Nat.pow_lt_pow_right (by decide)
      rw [Nat.mul_assoc, Nat.mul_assoc] at heavy
      rw [← Nat.mul_assoc T ρ 2]
      omega
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_succ _) _

/-- Keep every other distinct integer part. Picking any actual exponent
in each retained bin gives a gap of at least T between exponents. -/
theorem thin {A : Finset ℕ} (ht : 0 < T) (len : 2*m ≤ A.card + 1) :
    ∃ f : Fin m → ℕ, (∀ i, f i ∈ A) ∧
      ∀ u : Fin m → ℕ, (∀ i, u i / T = f i) → ∀ i j, i < j → u i + T ≤ u j := by
  let pick (i : Fin m) : Fin A.card := ⟨2*i.val, by omega⟩
  let g := A.orderEmbOfFin rfl
  refine ⟨fun i => g (pick i), fun i => A.orderEmbOfFin_mem rfl (pick i), ?_⟩
  intro u hu i j lt
  let k : Fin A.card := ⟨2*i.val+1, by omega⟩
  have e : g (pick i) + 2 ≤ g (pick j) := by
    have l := g.strictMono (show pick i < k from Fin.lt_def.mpr (by dsimp [pick,k]; omega))
    have r := g.strictMono (show k < pick j from Fin.lt_def.mpr (by dsimp [pick,k]; omega))
    omega
  have lo := Nat.lt_mul_div_succ (u i) ht
  have hi := Nat.mul_div_le (u j) T
  rw [hu, Nat.mul_succ] at lo
  rw [hu] at hi
  dsimp only at lo hi
  have mid := Nat.mul_le_mul_left T e
  rw [Nat.mul_add] at mid
  omega

end BDR.Sharp.Packet

namespace BDR.Sharp.MarkedGrid
open Finset

variable {n H q T Z m ρ : ℕ} {G : MarkedGrid n H q}
  {U : Type*} [Fintype U] {row lo hi : U → ℕ}
  {σ : U → ℤ} {C D₀ X : ℝ}

/-- At a particular visit, a repeated family lies inside the interval
reserved for corrections. Its binary exponent is u. -/
def PacketScale (G : MarkedGrid n H q) (row lo hi : U → ℕ) (T : ℕ)
    (w : U) (u : ℕ) : Prop :=
  ∃ a b, row w < H ∧ b < q ∧ lo w ≤ G.mark (row w) a ∧ G.mark (row w) b ≤ hi w ∧
    ∃ r, G.Repeated (row w) a b (repetitionCount T) (2^u) r

/-- Convert separated scales at one or several visits to the additional
family of corrections in the integer exchange lemma. -/
theorem differences_of_scales (ht : 200 ≤ T) (hr : 1 ≤ ρ) (hm : 100*ρ ≤ m)
    (hm' : m ≤ 2*T) (hc : 0 ≤ C) (hc' : C ≤ (2^T)^ρ)
    (hd : (2 : ℝ)^(T+Z) ≤ D₀) (hx : D₀ ≤ X)
    (sign : ∀ w, σ w = 1 ∨ σ w = -1)
    (v : Fin m → U) (u : Fin m → ℕ)
    (scales : ∀ i, G.PacketScale row lo hi T (v i) (u i))
    (sep : ∀ i j, i < j → u i + T ≤ u j) (top : ∀ i, u i ≤ Z) :
    GridDifferences σ C D₀ X (Available G row lo hi) := by
  classical
  unfold PacketScale at scales
  choose a b hrw hb hl hh family using scales
  choose r rep using family
  obtain ⟨room, small⟩ := Packet.width_room ht hm'
  obtain ⟨f, dis, bins⟩ := select_reversals (row := fun i => row (v i)) r rep room small sep top
  let w (t : Fin m × Fin (Packet.width T)) := v t.1
  let pick (t : Fin m × Fin (Packet.width T)) := r t.1 (f t)
  have inside (t) : row (w t) < H ∧ (pick t).right+1 < q ∧
      lo (w t) ≤ G.mark (row (w t)) (pick t).left ∧
      G.mark (row (w t)) ((pick t).right+1) ≤ hi (w t) := by
    obtain ⟨l,h⟩ := (rep t.1).inside (f t)
    have end' := hb t.1
    have first := (r t.1 (f t)).ordered.trans (h.trans end')
    exact ⟨hrw _, by dsimp [pick]; omega,
      (hl _).trans (G.mark_mono (hrw _) l first),
      (G.mark_mono (hrw _) (show (r t.1 (f t)).right + 1 ≤ b t.1 from h) end').trans (hh _)⟩
  apply bins.differences w σ sign _ _ hx (packet_available w row lo hi pick inside dis)
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hc' 2)
      (by norm_num : (0:ℝ) ≤ 2100))
    exact_mod_cast Packet.width_many ht hr hm
  · refine le_trans ?_ hd
    have fit : m * Packet.width T ≤ 2^T := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans small
    rw [pow_add]
    exact_mod_cast Nat.mul_le_mul_right (2^Z) fit

/-- Every distinct integer part has an actual height as witness. Keep
alternate integer parts so the retained binary exponents are separated. -/
theorem differences_of_packet_bins {A : Finset ℕ} (ht : 200 ≤ T) (hr : 1 ≤ ρ)
    (many : 200*ρ ≤ A.card) (few : A.card ≤ 2*T)
    (hc : 0 ≤ C) (hc' : C ≤ (2^T)^ρ) (hd : (2 : ℝ)^(T+Z) ≤ D₀) (hx : D₀ ≤ X)
    (sign : ∀ w, σ w = 1 ∨ σ w = -1)
    (bins : ∀ j ∈ A, ∃ w u, u ≤ Z ∧ u / T = j ∧ G.PacketScale row lo hi T w u) :
    GridDifferences σ C D₀ X (Available G row lo hi) := by
  obtain ⟨f, hf, sep⟩ := Packet.thin (m := 100*ρ) (A := A) (T := T) (by omega) (by omega)
  choose v u top eq scales using fun i => bins _ (hf i)
  exact differences_of_scales ht hr le_rfl (by omega) hc hc' hd hx sign v u scales (sep u eq) top

end BDR.Sharp.MarkedGrid
