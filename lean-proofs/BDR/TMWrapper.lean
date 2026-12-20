import BDR.TMScan
import BDR.TMCompiler
import BDR.RankChoice

/-!
# The outer machine and its input-length bound

For a yes-instance each degree is below n and takes at most n bits.
Reject longer inputs after one pass. On the remaining inputs even
repeated scans can be charged to the size parameter n.
-/

namespace BDR.Machine
open Ops

structure Input where
  n : ℕ
  d : Fin n → ℕ
  short : (degreeInput d).length ≤ n*(n+1)

def inputs (W : ℕ → ℕ) (le : ∀ n, n ≤ W n) : Env where
  I := Input
  base i := W i.n
  arg i := expand (degreeInput i.d)
  fit := by
    have n : Poly (fun i : Input => W i.n) Input.n :=
      (Poly.self _).mono (fun i => le i.n)
    exact ((Poly.const 2).mul (n.mul (n.add (Poly.const 1)))).mono
      (fun i => (expand_length _).trans (Nat.mul_le_mul_left _ i.short))

namespace Scan

def limit : Env := ⟨ℕ,id,num,by simp only [num_length]; exact Poly.self _⟩

theorem limit_run : ∃ (p : Prog) (u : ℕ),
    ∀ n, Does p (num n) (num (n*(n+1))) ((n+2)^u) := by
  have v : Val limit id := Can.arg limit
  exact (v.mul v.succ).can

def wipeB : Prog := .loop (fun v => v.b.isSome) popB
def wipeD : Prog := .loop (fun v => v.d.isSome) (.act fun _ => ⟨.stay,.stay,.stay,.pop⟩)

theorem wipeB_run (a x d : Stack) :
    Run wipeB ⟨a,x,[],d⟩ ⟨a,[],[],d⟩ (2*x.length+1) := by
  induction x with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    exact .more rfl .act ih

theorem wipeD_run (a d : Stack) :
    Run wipeD ⟨a,[],[],d⟩ ⟨a,[],[],[]⟩ (2*d.length+1) := by
  induction d with
  | nil => exact .stop rfl
  | cons v d ih =>
    rw [List.length_cons,show 2*(d.length+1)+1 = 1+1+(2*d.length+1) by omega]
    exact .more rfl .act ih

def reject : Prog := wipeB >>ₛ wipeD >>ₛ popA >>ₛ push false

theorem reject_run (b d : Stack) :
    Run reject ⟨[none],b,[],d⟩ (answer false) (2*b.length+2*d.length+4) := by
  rw [show 2*b.length+2*d.length+4 = (2*b.length+1)+((2*d.length+1)+(1+1)) by omega]
  exact (wipeB_run _ b d).seq ((wipeD_run _ d).seq (.seq .act .act))

def emit : Prog :=
  .test (fun v => present v.a) (popA >>ₛ popA >>ₛ push true) (popA >>ₛ push false)

theorem emit_run (b : Bool) : Run emit ⟨block (flag b) [],[],[],[]⟩ (answer b) 4 := by
  cases b
  · exact Run.le (i := 3) (.no rfl (.seq .act .act)) (by decide)
  · exact .yes rfl (.seq .act (.seq .act .act))

def dispatch (p : Prog) : Prog :=
  .test (fun v => v.d.isSome) reject (clear >>ₛ restore >>ₛ p >>ₛ emit)

theorem dispatch_run (x : Stack) (m : ℕ) (p : Prog) (b : Bool) (t : ℕ)
    (long : m < x.length → b = false)
    (short : x.length ≤ m → Does p (expand x) (flag b) t) :
    Run (dispatch p)
      ⟨block (num (m-x.length)) [],x.reverse,[],tallies (x.length-m)⟩
      (answer b) (4*x.length+2*m+t+7) := by
  by_cases hm : m < x.length
  · have nonempty : (tallies (x.length-m)).head?.isSome = true := by
      cases h : x.length-m with
      | zero => omega
      | succ => rfl
    rw [long hm,Nat.sub_eq_zero_of_le hm.le]
    have h := reject_run x.reverse (tallies (x.length-m))
    rw [List.length_reverse,tallies_length] at h
    exact Run.le (i := 2*x.length+2*(x.length-m)+4+1) (.yes nonempty h) (by omega)
  · have hs := short (by omega)
    rw [Nat.sub_eq_zero_of_le (by omega : x.length ≤ m)]
    have h := (erase (num (m-x.length)) [] x.reverse [] []).seq
      ((restore_run x).seq ((hs [] [] [] []).seq (emit_run b)))
    rw [num_length] at h
    exact (Run.no (p := reject) (g := fun v => v.d.isSome) rfl h).le (by omega)

def main (q p : Prog) : Prog := prepare >>ₛ q >>ₛ compareSize >>ₛ dispatch p

variable {W : ℕ → ℕ} (le : ∀ n, n ≤ W n)

theorem main_run (h : Check (inputs W le) (fun i : Input => BDR.Realizable i.d)) :
    ∃ (p : Prog) (e : ℕ), ∀ n (d : Fin n → ℕ), ∃ b : Bool,
      (b = true ↔ BDR.Realizable d) ∧
      Run p (start (degreeInput d)) (answer b) (6*(degreeInput d).length+(W n + 2)^e) := by
  classical
  obtain ⟨q,u,hq⟩ := limit_run
  obtain ⟨p,v,hp⟩ := h.can
  let time (n : ℕ) := 2*n+5+(n+2)^u+(2*(n*(n+1))+1)+(2*(n*(n+1))+(W n+2)^v+7)
  have size : Poly W time := by
    have a : Poly W id := (Poly.self W).mono le
    have b := (Poly.const 2).mul (a.mul (a.add (Poly.const 1)))
    exact (((((Poly.const 2).mul a).add (Poly.const 5)).add
      ((a.add (Poly.const 2)).pow u)).add (b.add (Poly.const 1))).add
      ((b.add (Poly.pow_base v)).add (Poly.const 7))
  obtain ⟨e,he⟩ := size
  refine ⟨main q p,e,?_⟩
  intro n d
  let x := degreeInput d
  let b := decide (BDR.Realizable d)
  refine ⟨b,decide_eq_true_iff,?_⟩
  have first := prepare_run (degreeInput d)
  rw [del_input] at first
  have last := dispatch_run x (n*(n+1)) p b ((W n+2)^v)
    (fun lt => decide_eq_false (fun yes => lt.not_ge (input_length d yes.degree_lt)))
    (fun short => hp ⟨n,d,short⟩)
  have run := first.seq ((hq n [] x.reverse [] (tallies x.length)).seq
    ((compare_run x.reverse (n*(n+1)) x.length).seq last))
  apply run.le
  have := he n
  unfold time at this
  unfold x
  omega

end Scan
end BDR.Machine
