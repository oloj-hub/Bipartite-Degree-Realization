import BDR.TMInput

/-!
# A linear pass over unrestricted input

The machine saves the reversed input on B, counts the separators on C,
and counts all symbols on D. It can now compare the input length with
n(n+1) before invoking any algorithm that scans its input repeatedly.
-/

namespace BDR.Machine.Scan

open Ops

def tallies (n : ℕ) : Stack := (num n).map some

@[simp] theorem tallies_zero : tallies 0 = [] := rfl
@[simp] theorem tallies_succ (n : ℕ) : tallies (n+1) = some false :: tallies n := rfl
@[simp] theorem tallies_length (n : ℕ) : (tallies n).length = n := by simp [tallies]

private theorem tick (n : ℕ) (a : Stack) :
    tallies n ++ some false :: a = tallies (n+1) ++ a := by
  unfold tallies num
  rw [List.replicate_succ',List.map_append,List.append_assoc]
  rfl

def scanOne : Prog := .act fun v =>
  ⟨.pop,.put (top v.a),if (top v.a).isSome then .stay else .put (some false),
    .put (some false)⟩

def scan : Prog := .loop (fun v => v.a.isSome) scanOne

theorem scan_run (x b c d : Stack) :
    Run scan ⟨x,b,c,d⟩
      ⟨[],x.reverse ++ b,tallies (delimiters x) ++ c,tallies x.length ++ d⟩ (2*x.length+1) := by
  induction x generalizing b c d with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega, ← tick]
    cases v with
    | none =>
      rw [delimiters,← tick]
      exact .more rfl .act (ih _ _ _)
    | some v => exact .more rfl .act (ih _ _ _)

def beginScan : Prog := .act fun _ => ⟨.stay,.stay,.put none,.stay⟩
def markA : Prog := .act fun _ => ⟨.put none,.stay,.stay,.stay⟩
def prepare : Prog := beginScan >>ₛ scan >>ₛ markA >>ₛ fromC

theorem prepare_run (x : Stack) :
    Run prepare (start x)
      ⟨block (num (delimiters x)) [],x.reverse,[],tallies x.length⟩
      (2*x.length+2*delimiters x+5) := by
  have h := scan_run x [] [none] []
  rw [List.append_nil,List.append_nil] at h
  have k := fromC_run (num (delimiters x)) [none] x.reverse [] (tallies x.length)
  rw [num_length,show (num (delimiters x)).reverse = num (delimiters x) by simp [num]] at k
  rw [show 2*x.length+2*delimiters x+5 = 1+((2*x.length+1)+(1+(2*delimiters x+2))) by omega]
  exact .seq .act (h.seq (.seq .act k))

def compareOne : Prog := .act fun _ => ⟨.pop,.stay,.stay,.pop⟩
def compareSize : Prog := .loop (fun v => present v.a && v.d.isSome) compareOne

theorem compare_run (x : Stack) (n m : ℕ) :
    Run compareSize ⟨block (num n) [],x,[],tallies m⟩
      ⟨block (num (n-m)) [],x,[],tallies (m-n)⟩ (2*n+1) := by
  induction n generalizing m with
  | zero => rw [Nat.zero_sub]; exact .stop rfl
  | succ n ih =>
    cases m with
    | zero =>
      rw [Nat.zero_sub]
      exact (Run.stop (g := fun v => present v.a && v.d.isSome) (p := compareOne)
        (s := ⟨block (num (n+1)) [],x,[],[]⟩) rfl).le (Nat.le_add_left _ _)
    | succ m =>
      rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub,
        show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
      exact .more rfl .act (ih m)

def expandOne : Prog :=
  .test (fun v => present v.b)
    (bToA >>ₛ push true)
    (.act (fun _ => ⟨.put (some false),.pop,.stay,.stay⟩))

def restore : Prog := .loop (fun v => v.b.isSome) expandOne

private theorem expand_append (x y : Stack) :
    expand (x ++ y) = expand x ++ expand y := by
  induction x with
  | nil => rfl
  | cons v x ih => cases v <;> simp [expand,ih]

private theorem restore_aux (x : Stack) (a : Stack) :
    Run restore ⟨a,x,[],[]⟩ ⟨(expand x.reverse).map some ++ a,[],[],[]⟩ (4*x.length+1) := by
  induction x generalizing a with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.length_cons,show 4*(x.length+1)+1 = 3+1+(4*x.length+1) by omega,
      List.reverse_cons,expand_append,List.map_append,List.append_assoc]
    cases v with
    | none =>
      apply Run.more (p := expandOne) (g := fun v => v.b.isSome) rfl
        (t := ⟨some false::a,x,[],[]⟩)
      · exact Run.le (i := 2) (.no rfl .act) (by decide)
      · exact ih _
    | some b =>
      apply Run.more (p := expandOne) (g := fun v => v.b.isSome) rfl
        (t := ⟨some true::some b::a,x,[],[]⟩)
      · exact .yes rfl (.seq .act .act)
      · exact ih _

theorem restore_run (x : Stack) :
    Run restore ⟨[none],x.reverse,[],[]⟩
      ⟨block (expand x) [],[],[],[]⟩ (4*x.length+1) := by
  have h := restore_aux x.reverse [none]
  rw [List.reverse_reverse,List.length_reverse] at h
  exact h

end BDR.Machine.Scan
