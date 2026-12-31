import BDR.Lower.NoFlow

/-!
# Recording the split of a line

Mark the two occurrences for each time t. They need not be
distinguishable by value. A split still assigns some subset of the
two marked occurrences to the outgoing edge. Record the excess δ
over one occurrence there, and the signed step s it represents.
-/
namespace BDR.Lower.Tree
open Multiset
variable (T : Tree)

structure PairOK (i t : ℕ) (u v : Bag) (δ s : ℤ) : Prop where
  total : u+v = T.slot T.w.len i 1 t + T.slot T.w.len i (-1) t
  count : num u = 1+δ
  unit : |δ| ≤ 1
  step : δ = 0 → EitherSign s (T.w.len i t)
  size : |s| ≤ T.w.B
  value : u.sum = (1+δ)*(T.center i t + T.tag i t) + T.w.g*(4*T.w.N+freq T.w i t)*s

theorem straight (i t : ℕ) :
    T.PairOK i t (T.slot T.w.len i 1 t) (T.slot T.w.len i (-1) t) 0 (T.w.len i t) := by
  have h := T.ok.bound i t
  have b := T.w.big
  exact ⟨rfl,by simp [slot],by decide,fun _ => .inl rfl,by rw [abs_le]; omega,
    by simp [slot,pay]⟩

theorem smallPart {x : Bag} {z : ℤ} (h : x ≤ {z}) : x = 0 ∨ x = {z} := by
  have := num_le h
  rw [num_one] at this
  have := num_nn x
  by_cases e : num x = 0
  · exact .inl (of_num_zero e)
  · exact .inr (of_num_eq h (by rw [num_one]; omega))

theorem pair_split {i t : ℕ} {u v : Bag}
    (h : u+v = T.slot T.w.len i 1 t + T.slot T.w.len i (-1) t) :
    ∃ δ s, T.PairOK i t u v δ s := by
  have b := T.w.big
  have a := T.ok.bound i t
  obtain ⟨x,y,hx,hy,rfl⟩ := parts ((le_add_right u v).trans_eq h)
  rcases smallPart hx with rfl|rfl <;> rcases smallPart hy with rfl|rfl
  · exact ⟨-1,0,h,by simp,by decide,by simp,by rw [abs_le]; omega,by simp⟩
  · refine ⟨0,-T.w.len i t,h,by simp,by decide,fun _ => .inr rfl,by rw [abs_le]; omega,?_⟩
    simp [pay]
  · refine ⟨0,T.w.len i t,h,by simp,by decide,fun _ => .inl rfl,by rw [abs_le]; omega,?_⟩
    simp [pay]
  · refine ⟨1,0,h,by rw [num_add,num_one,num_one],by decide,by simp,by rw [abs_le]; omega,?_⟩
    simp only [sum_add,sum_singleton,pay]
    ring

/-- The two marker subbags change hands. The slots u and v record
the allocations to the outgoing and incoming edges, respectively. -/
structure Allocation where
  gone : Bag
  came : Bag
  u : ℕ → Bag
  v : ℕ → Bag
  δ : ℕ → ℤ
  s : ℕ → ℤ

structure Assigns (i : ℕ) (x y : Bag) (a : Allocation) : Prop where
  leave : a.gone ≤ T.stockMarks i 1
  enter : a.came ≤ T.stockMarks i (-1)
  give : x + a.gone = T.stockPins i 1 + T.stockMarks i 1 + a.came + pref T.w.p a.u
  take : y + a.came = T.stockPins i (-1) + T.stockMarks i (-1) + a.gone + pref T.w.p a.v
  slots : ∀ t < T.w.p, T.PairOK i t (a.u t) (a.v t) (a.δ t) (a.s t)

def plain (i : ℕ) : Allocation :=
  ⟨0,0,T.slot T.w.len i 1,T.slot T.w.len i (-1),fun _ => 0,T.w.len i⟩

theorem default_split (i : ℕ) : T.Assigns i (full (T.stock i 1))
    (full (T.stock i (-1))) (T.plain i) := by
  refine ⟨zero_le _,zero_le _,?_,?_,fun t _ => T.straight i t⟩ <;>
    simp only [plain,T.reference,T.filled_eq,add_zero]

theorem allocate {i : ℕ} {x y : Bag} (h : Share (T.stock i 1) (T.stock i (-1)) x y) :
    ∃ a, T.Assigns i x y a := by
  obtain ⟨l,r,e,rfl,rfl⟩ := h
  simp only [stock] at e
  rw [add_add_add_comm,← pref_plus] at e
  obtain ⟨m,p,n,q,hm,hp,rfl,rfl⟩ := divide e
  obtain ⟨k,c,g,o,l₀,r₀,rfl,rfl⟩ := divide hm
  obtain ⟨u,v,uv,rfl,rfl⟩ := divide_pref hp
  choose! δ s info using fun t (ht : t < T.w.p) => T.pair_split (uv t ht)
  refine ⟨⟨g,c,u,v,δ,s⟩,(le_add_left _ _).trans_eq l₀,(le_add_right _ _).trans_eq r₀,
    ?_,?_,info⟩
  · simp only [stock,← l₀]
    ac_rfl
  · simp only [stock,← r₀]
    ac_rfl

end BDR.Lower.Tree
