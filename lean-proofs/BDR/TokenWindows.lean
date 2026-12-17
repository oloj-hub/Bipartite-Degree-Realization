import BDR.ContactData

/-!
# From swaps of named occurrences to exchange windows

Track spans are half-open, while grade intervals include both ends.
Increasing and reflected rows exchange the roles of the two endpoints.
-/

namespace BDR.Exchange

/-- Disjoint grade ranges allow us to subtract both windows at once. -/
private theorem separated_add {T P Q : Multiset ℕ} (hp : P ≤ T) (hq : Q ≤ T)
    (sep : ∀ x ∈ P, ∀ y ∈ Q, y < x) : P + Q ≤ T := by
  apply Multiset.le_iff_count.mpr
  intro z
  rw [Multiset.count_add]
  by_cases hz : z ∈ P
  · have hq' : z ∉ Q := fun h => (lt_irrefl _) (sep z hz z h)
    rw [Multiset.count_eq_zero_of_notMem hq', add_zero]
    exact Multiset.count_le_of_le _ hp
  · rw [Multiset.count_eq_zero_of_notMem hz, zero_add]
    exact Multiset.count_le_of_le _ hq

/-- Decompose the original sides as unused occurrences and selected copies. -/
theorem decompose_windows {R S : Multiset ℕ} {X Y : Window}
    (xl : X.lower ≤ R) (xu : X.upper ≤ S) (yu : Y.upper ≤ R) (yl : Y.lower ≤ S)
    (hsep : Y.hi < X.lo) : ∃ U V, R = side U X Y ∧ S = side V Y X := by
  have hR : X.lower + Y.upper ≤ R := by
    apply separated_add xl yu
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hy
    exact lt_of_le_of_lt (Y.inside q hq).2.2 (lt_of_lt_of_le hsep (X.inside p hp).1)
  have hS : Y.lower + X.upper ≤ S := by
    rw [add_comm]
    apply separated_add xu yl
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hy
    have := X.inside p hp
    have := Y.inside q hq
    omega
  refine ⟨R - (X.lower + Y.upper), S - (Y.lower + X.upper), ?_, ?_⟩
  · rw [side, add_assoc, Multiset.sub_add_cancel hR]
  · rw [side, add_assoc, Multiset.sub_add_cancel hS]

end BDR.Exchange

namespace BDR.OrderedGrid.Grid

open BDR.Exchange

private theorem selected_occurrences {c : ℕ} (d : ℕ → ℕ) (A : Finset (Fin c))
    {f : Fin c → ℕ} {T : Finset ℕ} (inj : Function.Injective f)
    (mem : ∀ j, f j ∈ T) : A.val.map (d ∘ f) ≤ T.val.map d := by
  let e : Fin c ↪ ℕ := ⟨f,inj⟩
  have sub : A.map e ⊆ T := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    exact mem j
  rw [← Multiset.map_map]
  exact Multiset.map_le_map (Finset.val_le_iff.mpr sub)

/-- Apply the degree map only after selecting token identities, so that
repeated grades are accounted for with the correct multiplicities. -/
private theorem make_window {c : ℕ} {lo hi gain : ℕ} {R S : Finset ℕ}
    (d : ℕ → ℕ) (A : Finset (Fin c)) (f g : Fin c → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : ∀ j, f j ∈ R) (hs : ∀ j, g j ∈ S)
    (bounds : ∀ j, lo ≤ d (f j) ∧ d (f j) < d (g j) ∧ d (g j) ≤ hi)
    (sum : ∑ j ∈ A, (d (g j) - d (f j)) = gain) :
    ∃ W : Window, (W.lo = lo ∧ W.hi = hi) ∧ W.gain = gain ∧
      W.lower ≤ R.val.map d ∧ W.upper ≤ S.val.map d := by
  let pairs := A.val.map (fun j => (d (f j), d (g j)))
  have inside : ∀ p ∈ pairs, lo ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ hi := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hp
    exact bounds j
  let W : Window := ⟨lo,hi,pairs,inside⟩
  refine ⟨W,⟨rfl,rfl⟩,?_,?_,?_⟩
  · rw [Window.gain_eq_sum]
    simp only [W,pairs,Multiset.map_map,Function.comp_def]
    rw [← Finset.sum_eq_multiset_sum, sum]
  · simp only [Window.lower,W,pairs,Multiset.map_map]
    exact selected_occurrences d A hf hr
  · simp only [Window.upper,W,pairs,Multiset.map_map]
    exact selected_occurrences d A hg hs

variable {N h r n i a s gain : ℕ} {R S : Finset ℕ} {d : ℕ → ℕ} {isX : ℕ → Bool}
    (G : Grid N h r)

/-- A reflected row: the rightmost position is one less than the exclusive
upper endpoint, and it gives the smallest grade in the window. -/
def AtX (n i a s : ℕ) (X : Window) : Prop :=
  X.lo = n + 1 - G.hi i (a+s) ∧ X.hi = n - G.lo i a

/-- An increasing row uses the original positions as grades. -/
def AtY (i a s : ℕ) (Y : Window) : Prop :=
  Y.lo = G.lo i a ∧ Y.hi = G.hi i (a+s) - 1

/-- On a reflected row the earlier token is the larger degree. -/
theorem earns_X (data : G.TokenData n d R S isX) (hi : i < h) (hx : isX i = true)
    (earns : G.Earns i a s gain) :
    ∃ X : Window, G.AtX n i a s X ∧ X.gain = gain ∧
      X.lower ≤ R.val.map d ∧ X.upper ≤ S.val.map d := by
  obtain ⟨c,M,f,g,ok,A,_,total⟩ := earns
  have up (j) := Finset.mem_filter.mp (ok.up_mem j)
  have down (j) := Finset.mem_filter.mp (ok.down_mem j)
  have e (j) := data.dec i _ hi hx (Finset.mem_union.mpr (Or.inl (up j).1))
  have e' (j) := data.dec i _ hi hx (Finset.mem_union.mpr (Or.inr (down j).1))
  apply make_window (lo := n+1-G.hi i (a+s)) (hi := n-G.lo i a) (R := R) (S := S)
    d A g f ok.down_inj ok.up_inj
  · intro j
    rw [← data.down i hi]
    exact (down j).1
  · intro j
    rw [← data.up i hi]
    exact (up j).1
  · intro j
    have h₁ := e j
    have h₂ := e' j
    have h₃ := (up j).2
    have h₄ := (down j).2
    have h₅ := (ok.gain j).1
    omega
  · refine Eq.trans ?_ total
    apply Finset.sum_congr rfl
    intro j _
    have := e j
    have := e' j
    omega

/-- On an increasing row the earlier token is the smaller degree. -/
theorem earns_Y (data : G.TokenData n d R S isX) (hi : i < h) (hy : isX i = false)
    (earns : G.Earns i a s gain) :
    ∃ Y : Window, G.AtY i a s Y ∧ Y.gain = gain ∧
      Y.lower ≤ S.val.map d ∧ Y.upper ≤ R.val.map d := by
  obtain ⟨c,M,f,g,ok,A,_,total⟩ := earns
  have up (j) := Finset.mem_filter.mp (ok.up_mem j)
  have down (j) := Finset.mem_filter.mp (ok.down_mem j)
  have e (j) := data.inc i _ hi hy (Finset.mem_union.mpr (Or.inl (up j).1))
  have e' (j) := data.inc i _ hi hy (Finset.mem_union.mpr (Or.inr (down j).1))
  apply make_window (lo := G.lo i a) (hi := G.hi i (a+s)-1) (R := S) (S := R)
    d A f g ok.up_inj ok.down_inj
  · intro j
    rw [← data.up i hi]
    exact (up j).1
  · intro j
    rw [← data.down i hi]
    exact (down j).1
  · intro j
    have h₁ := e j
    have h₂ := e' j
    have h₃ := (up j).2
    have h₄ := (down j).2
    have h₅ := (ok.gain j).1
    omega
  · refine Eq.trans ?_ total
    apply Finset.sum_congr rfl
    intro j _
    rw [e j,e' j]

/-- Extract the two exchange windows in grade order while retaining their
indices and separation in track order. The upper row uses the later tracks. -/
theorem exchange_windows (data : G.TokenData n d R S isX) (gains : G.EqualGains) :
    ∃ i a s b t X Y, i+3 < h ∧ 0 < s ∧ 0 < t ∧ 3 ≤ b ∧ b+t+1 ≤ a ∧ a+s+3 ≤ r ∧
      ((isX (i+1) = true ∧ G.AtX n (i+1) a s X ∧ G.AtY (i+2) b t Y) ∨
       (isX (i+1) = false ∧ G.AtY (i+1) a s Y ∧ G.AtX n (i+2) b t X)) ∧
      X.gain = Y.gain ∧ 0 < X.gain ∧ X.lower ≤ R.val.map d ∧ X.upper ≤ S.val.map d ∧
      Y.upper ≤ R.val.map d ∧ Y.lower ≤ S.val.map d := by
  obtain ⟨i,a,s,b,t,gain,hi,hs,ht,hb,gap,hr,pos,F,J⟩ := gains
  have alt : isX (i+1) ≠ isX (i+2) := data.alt (i+1) (by omega)
  cases e : isX (i+1) with
  | true =>
    have e' : isX (i+2) = false := by cases h' : isX (i+2) <;> simp_all
    obtain ⟨X,hx,gx,xl,xu⟩ := G.earns_X data (by omega) e F
    obtain ⟨Y,hy,gy,yl,yu⟩ := G.earns_Y data (by omega) e' J
    exact ⟨i,a,s,b,t,X,Y,hi,hs,ht,hb,gap,hr,Or.inl ⟨e,hx,hy⟩,
      gx.trans gy.symm,by omega,xl,xu,yu,yl⟩
  | false =>
    have e' : isX (i+2) = true := by cases h' : isX (i+2) <;> simp_all
    obtain ⟨Y,hy,gy,yl,yu⟩ := G.earns_Y data (by omega) e F
    obtain ⟨X,hx,gx,xl,xu⟩ := G.earns_X data (by omega) e' J
    exact ⟨i,a,s,b,t,X,Y,hi,hs,ht,hb,gap,hr,Or.inr ⟨e,hy,hx⟩,
      gx.trans gy.symm,by omega,xl,xu,yu,yl⟩

end BDR.OrderedGrid.Grid
