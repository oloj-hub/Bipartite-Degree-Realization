import BDR.Lower.Symbols

/-!
# Three colors suffice to check a CNF clause

A Boolean vertex avoids the third color. To choose the next accumulator
z from x and y, attach a triangle to x, y, and the opposite of z.
The triangle can be colored exactly when its three neighbors are not all
equal. Hence truth can pass through a clause or enter at a true literal.
-/
namespace BDR.Lower

abbrev Trit := Fin 3
abbrev Edges (α : Type) := List (α × α)

def Proper {α : Type} (c : α → Trit) (l : Edges α) : Prop :=
  ∀ e ∈ l, c e.1 ≠ c e.2

@[simp] theorem proper_append {α : Type} {c : α → Trit} {l m : Edges α} :
    Proper c (l ++ m) ↔ Proper c l ∧ Proper c m := List.forall_mem_append

namespace Color

inductive V where
  | T | F | B
  | atom (i : ℕ) (b : Bool)
  | slot (k : ℕ) (j : Fin 5)
deriving DecidableEq

open V

def acc (k : ℕ) := slot k 0

def start : Edges V := [(T,F),(T,B),(F,B),(acc 0,B),(acc 0,F)]

def localEdges (k : ℕ) : Symbol → Edges V
  | none => [(acc k,F),(acc (k+1),T),(acc (k+1),B)]
  | some (v,b) =>
    let p := atom v true
    let n := atom v false
    let z := acc (k+1)
    let z' := slot (k+1) 1
    let u := slot (k+1) 2
    let w := slot (k+1) 3
    let t := slot (k+1) 4
    [(p,B),(n,B),(p,n),(z,B),(z',B),(z,z'),(u,w),(w,t),(u,t),
     (u,acc k),(w,atom v b),(t,z')]

def tests : List Symbol → Edges V
  | [] => []
  | x::xs => localEdges xs.length x ++ tests xs

def graph (xs : List Symbol) : Edges V :=
  start ++ tests xs ++ [(acc xs.length,F)]

theorem two : ∀ t f b x : Trit, t ≠ f → t ≠ b → f ≠ b → x ≠ b → x ≠ f → x = t := by
  decide

theorem triangle : ∀ u w r x : Trit, u ≠ w → w ≠ r → u ≠ r → u ≠ x → w ≠ x → r ≠ x → False := by
  decide

def assignment (c : V → Trit) (v : ℕ) := decide (c (atom v true) = c T)

theorem sound {c : V → Trit} (init : Proper c start) {xs : List Symbol}
    (h : Proper c (tests xs)) :
    (scan (assignment c) xs).2 = true ∧ c (acc xs.length) ≠ c B ∧
      (c (acc xs.length) ≠ c F → (scan (assignment c) xs).1 = true) := by
  simp [Proper,start] at init
  obtain ⟨tf,tb,fb,z₁,_⟩ := init
  induction xs with
  | nil => exact ⟨rfl,z₁,fun _ => rfl⟩
  | cons x xs ih =>
    rw [tests,proper_append] at h
    obtain ⟨s,n,a⟩ := ih h.2
    have e := h.1
    rcases x with _ | ⟨v,b⟩
    · simp [Proper,localEdges] at e
      exact ⟨by simp [scan,s,a e.1],e.2.2,fun i =>
        (e.2.1 (two _ _ _ _ tf tb fb e.2.2 i)).elim⟩
    simp only [localEdges,Proper,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true] at e
    obtain ⟨pb,nb,pn,zb,ib,zi,uw,wr,ur,ux,wy,ri⟩ := e
    refine ⟨s,zb,?_⟩
    intro zf
    simp only [scan,Bool.or_eq_true,beq_iff_eq]
    by_cases xf : c (acc xs.length) = c F
    · left
      have zt := two _ _ _ _ tf tb fb zb zf
      have flip := two _ _ _ _ (Ne.symm tf) fb tb ib (by rw [← zt]; exact Ne.symm zi)
      have yf : c (atom v b) ≠ c F := by
        intro eq
        rw [xf] at ux
        rw [eq] at wy
        rw [flip] at ri
        exact triangle _ _ _ _ uw wr ur ux wy ri
      cases b
      · have yt := two _ _ _ _ tf tb fb nb yf
        exact decide_eq_false (by rw [← yt]; exact pn)
      · exact decide_eq_true (two _ _ _ _ tf tb fb pb yf)
    · exact Or.inr (a xf)

def tr (b : Bool) : Trit := if b then 0 else 1

theorem choice : ∀ x y : Bool, ∃ u w t : Trit, u ≠ w ∧ w ≠ t ∧ u ≠ t ∧
    u ≠ tr x ∧ w ≠ tr y ∧ t ≠ tr (!(y || x)) := by decide

def paint (a : ℕ → Bool) (f : ℕ → Fin 5 → Trit) : V → Trit
  | T => 0
  | F => 1
  | B => 2
  | atom v b => tr (a v == b)
  | slot k j => f k j

theorem stable (a : ℕ → Bool) {f g : ℕ → Fin 5 → Trit} (xs : List Symbol)
    (e : ∀ k ≤ xs.length, f k = g k)
    (h : Proper (paint a f) (tests xs)) : Proper (paint a g) (tests xs) := by
  induction xs with
  | nil => simp [tests,Proper]
  | cons x xs ih =>
    rw [tests,proper_append] at h ⊢
    refine ⟨?_,ih (fun k hk => e k (Nat.le_succ_of_le hk)) h.2⟩
    have u := h.1
    have e₀ := e xs.length (Nat.le_succ _)
    have e₁ := e (xs.length+1) le_rfl
    rcases x with _|⟨v,b⟩ <;> simpa [localEdges,Proper,paint,acc,e₀,e₁] using u

theorem complete (a : ℕ → Bool) (xs : List Symbol) (h : (scan a xs).2 = true) :
    ∃ f, f 0 0 = (0 : Trit) ∧ f xs.length 0 = tr (scan a xs).1 ∧
      Proper (paint a f) (tests xs) := by
  induction xs with
  | nil => exact ⟨fun _ _ => 0,rfl,rfl,by simp [tests,Proper]⟩
  | cons x xs ih =>
    have s : (scan a xs).2 = true := by
      rcases x with _|⟨v,b⟩ <;> simp [scan] at h <;> tauto
    obtain ⟨f,ini,cur,rest⟩ := ih s
    have step (z : Fin 5 → Trit) (e : z 0 = tr (scan a (x::xs)).1)
        (ok : Proper (paint a (Function.update f (xs.length+1) z)) (localEdges xs.length x)) :
        ∃ g, g 0 0 = (0 : Trit) ∧ g (x::xs).length 0 = tr (scan a (x::xs)).1 ∧
        Proper (paint a g) (tests (x::xs)) := by
      refine ⟨Function.update f (xs.length+1) z,by simp [ini],by simp [e],?_⟩
      rw [tests,proper_append]
      exact ⟨ok,stable a xs (fun k hk => (Function.update_of_ne (by omega : k ≠ xs.length+1) _ _).symm) rest⟩
    rcases x with _ | ⟨v,b⟩
    · have t := (Bool.and_eq_true _ _).mp h |>.1
      apply step (fun _ => 1) rfl
      simp [Proper,localEdges,paint,acc,cur,t,tr]
    · obtain ⟨u,w,r,uw,wr,ur,ux,wy,ri⟩ := choice (scan a xs).1 (a v == b)
      let b' := (a v == b) || (scan a xs).1
      let z : Fin 5 → Trit := fun i =>
        if i = 0 then tr b' else if i = 1 then tr (!b') else if i = 2 then u else
        if i = 3 then w else r
      apply step z rfl
      have atomGood : ∀ t : Bool, tr (t == true) ≠ 2 ∧ tr (t == false) ≠ 2 ∧
        tr (t == true) ≠ tr (t == false) := by decide
      have accGood : ∀ t : Bool, tr t ≠ 2 ∧ tr (!t) ≠ 2 ∧ tr t ≠ tr (!t) := by decide
      simp only [localEdges,Proper,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
        implies_true,and_true,acc,paint,Function.update_self, Function.update_of_ne
          (by omega : xs.length ≠ xs.length+1),cur]
      exact ⟨(atomGood _).1,(atomGood _).2.1,(atomGood _).2.2,(accGood b').1,
        (accGood b').2.1,(accGood b').2.2,uw,wr,ur,ux,wy,ri⟩

theorem graph_iff (xs : List Symbol) :
    (∃ c, Proper c (graph xs)) ↔ ∃ a, scan a xs = (true,true) := by
  simp only [graph,proper_append]
  constructor
  · rintro ⟨c,⟨i,t⟩,last⟩
    obtain ⟨s,_,h⟩ := sound i t
    exact ⟨assignment c, Prod.ext (h (last _ (List.mem_singleton_self _))) s⟩
  · rintro ⟨a,h⟩
    obtain ⟨f,ini,cur,t⟩ := complete a xs (by simp [h])
    exact ⟨paint a f,⟨by simp [Proper,start,paint,acc,ini],t⟩,
      by simp [Proper,paint,acc,cur,h,tr]⟩

end Color
end BDR.Lower
