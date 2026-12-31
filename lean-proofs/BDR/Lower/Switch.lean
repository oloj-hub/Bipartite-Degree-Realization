import BDR.Lower.Index

/-!
# A switch on three neighboring trits

N compares two adjacent cells for inequality. H replaces one cell by a
different trit. There are only 27 possible states. The following finite
calculation checks all inputs, including equal data values. No native
evaluation is used in the proof.
-/
namespace BDR.Lower.Switch

abbrev Triple := Trit × Trit × Trit

inductive Op where
  | H₀ | H₁ | H₂ | N₀ | N₁

open Op

def all : List Trit := [0,1,2]
def others (x : Trit) := all.filter (· != x)

theorem mem_all : ∀ x : Trit, x ∈ all := by decide

@[simp] theorem mem_others {x y : Trit} : y ∈ others x ↔ y ≠ x := by
  simp [others,mem_all]

def move (q : Op) (s : Triple) : List Triple :=
  let (x,y,z) := s
  match q with
  | H₀ => (others x).map (fun t => (t,y,z))
  | H₁ => (others y).map (fun t => (x,t,z))
  | H₂ => (others z).map (fun t => (x,y,t))
  | N₀ => if x = y then [] else [s]
  | N₁ => if y = z then [] else [s]

def run : List Op → List Triple → List Triple
  | [], s => s
  | q::qs, s => run qs (s.flatMap (move q)).eraseDups

def block := [H₁,N₀,H₁,N₁,H₁,N₀,N₁,H₀,N₀]

def program := [N₀,H₁,N₀,N₁,H₂,N₁] ++ block ++ [H₂,N₁] ++ block ++ [H₁,N₁]

def initial (x y : Trit) : List Triple := all.map (fun a => (a,x,y))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem table : ∀ x y : Trit,
    ((run program (initial x y)).map (fun s => (s.1,s.2.1))).eraseDups = [(y,x)] := by
  decide

end BDR.Lower.Switch
