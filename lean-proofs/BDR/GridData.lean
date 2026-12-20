import BDR.GridEnclose
import BDR.GridCommon

/-! # The growth argument on the actual stocks of one representative

For each common row, fix a visit time in the middle range of Q and
an enclosing primary type at that time. Keep the primary witnesses
alongside the data for growth, so that a copy can be requested on
either side of the panel.
-/

open Finset
namespace BDR.Sharp
open GridCommon

variable {n H q T D P ρ : ℕ} {G : MarkedGrid n H q}

structure EnclosingTypes (A : HeightArray G T) (r : Rows T (T^5) A.u) (P : ℕ) where
  time : ℕ → ℕ
  U : ℕ → ℕ
  N : ℕ → ℕ
  visit : ∀ x, r.L ≤ x → x ≤ r.R →
    7*T ≤ time x ∧ time x ≤ 15*T/2 ∧ r.Q.row (time x) = x
  gain : ∀ x, r.L ≤ x → x ≤ r.R → T+P ≤ U x ∧ U x ≤ A.u x (time x)
  count : ∀ x, r.L ≤ x → x ≤ r.R → T+P ≤ N x ∧ N x ≤ Nat.clog 2 n
  primary : ∀ x, r.L ≤ x → x ≤ r.R →
    G.Primary (x+1) (A.I (12*T)).left (A.I (12*T)).right (2^(U x)) (2^(N x))
  encloses : ∀ x, r.L ≤ x → x ≤ r.R →
    (A.stock x).Encloses (N x) (U x) (A.oldLo x) (A.oldHi x)

private theorem row_interior {u : ℕ → ℕ → ℕ} {x : ℕ} (r : Rows T (T^5) u)
    (large : 30 ≤ T) (hl : r.L ≤ x) (hr : x ≤ r.R) : 0 < x ∧ x+1 < T^5 := by
  obtain ⟨a,b,_⟩ := r.bounds large hl hr
  have := r.center.left
  have := r.center.right
  omega

theorem HeightArray.enclosingTypes (A : HeightArray G T) (r : Rows T (T^5) A.u)
    (large : 30 ≤ T) (high : ∀ x, r.L ≤ x → x ≤ r.R →
      P+5*T ≤ min (A.u x (5*T)) (GridGrowth.mu A.u x (5*T))) :
    Nonempty (EnclosingTypes A r P) := by
  have one (x : ℕ) : ∃ t e m : ℕ, r.L ≤ x → x ≤ r.R →
      (7*T ≤ t ∧ t ≤ 15*T/2 ∧ r.Q.row t = x) ∧
      (T+P ≤ e ∧ e ≤ A.u x t) ∧ (T+P ≤ m ∧ m ≤ Nat.clog 2 n) ∧
      G.Primary (x+1) (A.I (12*T)).left (A.I (12*T)).right (2^e) (2^m) ∧
      (A.stock x).Encloses m e (A.oldLo x) (A.oldHi x) := by
    by_cases hx : r.L ≤ x ∧ x ≤ r.R
    · obtain ⟨lo,hi⟩ := row_interior r large hx.1 hx.2
      obtain ⟨t,ht,eq⟩ := mem_image.mp ((r.visit x).mp hx)
      obtain ⟨start,stop⟩ := mem_Icc.mp ht
      obtain ⟨e,m,a,b,c,d,first,both⟩ := A.enclosing_primary lo hi (high x hx.1 hx.2)
        (by omega : 6*T ≤ t) (by omega)
      exact ⟨t,e,m,fun _ _ => ⟨⟨start,stop,eq⟩,⟨a,b⟩,⟨c,d⟩,first,both⟩⟩
    · exact ⟨0,0,0,fun hl hr => (hx ⟨hl,hr⟩).elim⟩
  choose time U N spec using one
  exact ⟨time,U,N,fun x l h => (spec x l h).1,fun x l h => (spec x l h).2.1,
    fun x l h => (spec x l h).2.2.1,fun x l h => (spec x l h).2.2.2.1,
    fun x l h => (spec x l h).2.2.2.2⟩

namespace EnclosingTypes
variable {A : HeightArray G T} {r : Rows T (T^5) A.u} (E : EnclosingTypes A r P)

theorem gain_le_cube (large : 30 ≤ T) {x : ℕ} (hl : r.L ≤ x) (hr : x ≤ r.R) :
    E.U x ≤ T^3 := by
  have := (row_interior r large hl hr).2
  have := (E.visit x hl hr).2.1
  exact (E.gain x hl hr).2.trans (A.u_le_cube (by omega) (by omega))

theorem count_le_cube {x : ℕ} (hl : r.L ≤ x) (hr : x ≤ r.R) : E.N x ≤ T^3 :=
  (E.count x hl hr).2.trans
    (Nat.clog_le_of_le_pow (Nat.lt_pow_of_log_lt (by decide) A.size).le)

noncomputable def toData (reg : Regular T D (T^5) A.u) (large : 30 ≤ T)
    (sep : 2*r.center.M + T*T ≤ 2*P) (margin : 820*ρ ≤ T) : GridGrowth.Data T where
  L := r.L
  R := r.R
  center := r.center.row
  M := r.center.M
  P := P
  ρ := ρ
  u := A.u
  stock := A.stock
  lo := A.oldLo
  hi := A.oldHi
  U := E.U
  N := E.N
  large := large
  margin := margin
  separation := sep
  length := r.length
  mono x t t' hl hr h ht := by
    have := (row_interior r large hl hr).2
    exact A.u_mono (by omega) h (by omega)
  lower x t hl hr ht := by
    obtain ⟨a,b,_⟩ := r.bounds large hl hr
    exact r.center.floor reg (by omega) (by omega) (by omega)
  upper x hl hr := (r.bounds large hl hr).2.2
  signs x t hl hr ht h := by
    obtain ⟨a,b⟩ := row_interior r large hl.le hr.le
    exact A.stock_signs a b ht h
  groups x y t hl hr adj ht h := by
    obtain ⟨a,b⟩ := row_interior r large hl hr
    exact A.stock_groups a b adj ht h
  enclosing := E.encloses
  count x hl hr := (E.count x hl hr).1

end EnclosingTypes
end BDR.Sharp
