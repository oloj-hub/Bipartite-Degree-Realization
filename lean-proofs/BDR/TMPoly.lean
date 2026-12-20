import BDR.TMProject

/-!
# Uniform polynomial resources

The reference size may exceed the input length. This allows the
same closure lemmas to be used inside an exponential search. A
polynomial bound has one exponent for the entire family of inputs.
-/

namespace BDR.Machine

variable {I J : Type} {N f g h : I → ℕ}

def Poly (N f : I → ℕ) : Prop :=
  ∃ e : ℕ, ∀ i, f i ≤ (N i+2)^e

namespace Poly

theorem self (N : I → ℕ) : Poly N N := ⟨1, fun i => by simp⟩

theorem const (n : ℕ) : Poly N (fun _ => n) := by
  exact ⟨n, fun i => (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem pow_base (e : ℕ) : Poly N (fun i => (N i+2)^e) := ⟨e,fun _ => le_rfl⟩

theorem mono (h : Poly N f) (le : ∀ i, g i ≤ f i) : Poly N g := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun i => (le i).trans (he i)⟩

theorem add (a : Poly N f) (b : Poly N g) : Poly N (fun i => f i + g i) := by
  obtain ⟨k,hk⟩ := a
  obtain ⟨l,hl⟩ := b
  refine ⟨max k l + 1,fun i => ?_⟩
  have f' := (hk i).trans (Nat.pow_le_pow_right (by omega : 0 < N i + 2) (le_max_left k l))
  have g' := (hl i).trans (Nat.pow_le_pow_right (by omega : 0 < N i + 2) (le_max_right k l))
  rw [Nat.pow_succ]
  exact (show f i + g i ≤ (N i+2)^max k l * 2 by omega).trans
    (Nat.mul_le_mul_left _ (by omega))

theorem mul (a : Poly N f) (b : Poly N g) : Poly N (fun i => f i * g i) := by
  obtain ⟨k,hk⟩ := a
  obtain ⟨l,hl⟩ := b
  exact ⟨k+l,fun i => by rw [Nat.pow_add]; exact Nat.mul_le_mul (hk i) (hl i)⟩

theorem pow (a : Poly N f) (n : ℕ) : Poly N (fun i => f i ^ n) := by
  obtain ⟨k,hk⟩ := a
  exact ⟨k*n,fun i => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (hk i) _⟩

theorem sub (a : Poly N f) (p : J → I) : Poly (fun j => N (p j)) (fun j => f (p j)) := by
  obtain ⟨k,hk⟩ := a
  exact ⟨k,fun j => hk (p j)⟩

end Poly

/-- A family of inputs with a reference size and an available word. -/
structure Env where
  I : Type
  base : I → ℕ
  arg : I → Word
  fit : Poly base (fun i => (arg i).length)

instance : CoeSort Env Type := ⟨Env.I⟩

abbrev Small (E : Env) (f : E → ℕ) := Poly E.base f

/-- A single program transforms each argument into the required word.
The exponent is independent of the input. -/
def Can (E : Env) (x : E → Word) : Prop :=
  ∃ (p : Prog) (k : ℕ), ∀ i, Does p (E.arg i) (x i) ((E.base i+2)^k)

variable {E D F : Env} {x y : E → Word}

theorem Can.of_time {p : Prog} {t : E → ℕ}
    (small : Small E t) (run : ∀ i, Does p (E.arg i) (x i) (t i)) : Can E x := by
  obtain ⟨e,h⟩ := small
  exact ⟨p,e,fun i => (run i).le (h i)⟩

theorem Can.arg (E : Env) : Can E E.arg := ⟨Ops.nop,0,fun _ => Ops.same _⟩

theorem Can.size (h : Can E x) : Small E (fun i => (x i).length) := by
  obtain ⟨p,k,hp⟩ := h
  exact (E.fit.add (Poly.pow_base k)).mono (fun i => (hp i).size)

theorem Can.congr (h : Can E x) (e : ∀ i, x i = y i) : Can E y := funext e ▸ h

/-- Reindexing can restrict a family, or add loop variables to the
argument. The old argument must remain uniformly accessible. -/
structure Into (D E : Env) where
  fn : D → E
  base : ∀ i, D.base i = E.base (fn i)
  arg : Can D (fun i => E.arg (fn i))

instance : CoeFun (Into D E) (fun _ => D → E) := ⟨Into.fn⟩

theorem Into.small (r : Into D E) {f : E → ℕ} (h : Small E f) :
    Small D (fun i => f (r i)) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun i => by rw [r.base]; exact hk _⟩

theorem Can.pull (h : Can E x) (r : Into D E) : Can D (fun i => x (r i)) := by
  obtain ⟨p,k,hp⟩ := h
  obtain ⟨q,m,hq⟩ := r.arg
  apply Can.of_time ((Poly.pow_base m).add (Poly.pow_base k))
  intro i
  have H := hp (r i)
  rw [← r.base i] at H
  exact (hq i).seq H

def Into.thenDo (r : Into D E) (s : Into F D) : Into F E :=
  ⟨fun i => r (s i),fun i => (s.base i).trans (r.base _),r.arg.pull s⟩

def Env.restrict (E : Env) (P : E → Prop) : Env :=
  ⟨Subtype P, fun i => E.base i.val, fun i => E.arg i.val, E.fit.sub Subtype.val⟩

def Env.incl (E : Env) (P : E → Prop) : Into (E.restrict P) E :=
  ⟨Subtype.val,fun _ => rfl,Can.arg _⟩

end BDR.Machine
