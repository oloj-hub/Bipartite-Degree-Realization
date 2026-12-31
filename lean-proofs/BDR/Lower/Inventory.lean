import BDR.Lower.Groups

/-!
# Which occurrences are put on the two paths

The first path pairs X i with Y i. The second pairs Y i with X (i+1).
We index every array by its own group, so bx 0 and byCol f are unused.
A probe is an ordinary row as far as the matrix is concerned. It
belongs to group Y for the purpose of counting.
-/
namespace BDR.Lower

structure Margins where
  ax : ℕ → Bag
  ay : ℕ → Bag
  bx : ℕ → Bag
  byCol : ℕ → Bag

namespace Plan
open Multiset
variable (p : Plan)

def AX (i : ℕ) := (p.J (2*i)).1
def AY (i : ℕ) := (p.J (2*i)).2
def BX (i : ℕ) := (p.J (2*(i-1)+1)).2
def BY (i : ℕ) := (p.J (2*i+1)).1

def reference : Margins :=
  ⟨fun i => full (p.AX i),fun i => full (p.AY i),
    fun i => full (p.BX i),fun i => full (p.BY i)⟩

/-- The two levels of the horizontal part of gap i. -/
def across (i : ℕ) (y : ℤ) :=
  copies (p.K i-p.lag i) y + copies (p.lag i) (y+p.g)
def probes (i : ℕ) := copies p.g (p.probe i)
def stake (i : ℕ) := fixedOne (p.probe i) + loose (p.g-1) (p.probe i)
def low (i : ℕ) := p.bottom i - p.g
def baseY (i : ℕ) := p.bottom i + p.half
def gapA (i : ℕ) := if i < p.f then p.across i (p.top i) else 0
def gapB (i : ℕ) := if 0 < i ∧ i < p.f then p.across i (p.low i) else 0

def supplyA : Supply :=
  ⟨fun i => shiftStock (p.left i)
      (p.frame.stockX (p.V i+p.half) p.rest (p.AX i)),
   fun i => if i < p.f then p.stake i else 0,
   fun i => shiftStock (p.baseY i) (p.frame.stockY (p.AY i)) + (0,p.gapA i)⟩

def supplyB : Supply :=
  ⟨fun i => if 0 < i then shiftStock (p.left i)
      (p.frame.stockX p.half (p.rest+p.V i) (p.BX i)) else 0,
   fun i => if 0 < i ∧ i < p.f then p.stake i else 0,
   fun i => (if i < p.f then shiftStock (p.baseY i) (p.frame.stockY (p.BY i)) else 0)
      + (0,p.gapB i)⟩

def rowBlock (i : ℕ) (l r : ℤ) (x : Bag) :=
  shift (p.left i) (p.frame.withEnds l r x)
def colBlock (i : ℕ) (y : Bag) := shift (p.baseY i) (p.frame.extendY y)

def pathA (v : Margins) : Layout :=
  ⟨fun i => p.rowBlock i (p.V i+p.half) p.rest (v.ax i),
   fun i => if i < p.f then p.probes i else 0,
   fun i => p.colBlock i (v.ay i) + p.gapA i⟩

def pathB (v : Margins) : Layout :=
  ⟨fun i => if 0 < i then p.rowBlock i p.half (p.rest+p.V i) (v.bx i) else 0,
   fun i => if 0 < i ∧ i < p.f then p.probes i else 0,
   fun i => (if i < p.f then p.colBlock i (v.byCol i) else 0) + p.gapB i⟩

theorem stake_all (i : ℕ) : full (p.stake i) = p.probes i := by
  have h := p.gp
  rw [stake,full_add,full_fixedOne,full_loose,probes]
  have v := copies_add (by decide : (0:ℤ) ≤ 1) (show 0 ≤ p.g-1 by omega) (p.probe i)
  rw [show 1+(p.g-1) = p.g by omega] at v
  rw [v]; rfl

theorem supplyA_eq : p.supplyA.useAll = p.pathA p.reference := by
  unfold Groups.useAll supplyA pathA reference rowBlock colBlock
  simp only [full_shift,Guard.full_stockX,Guard.full_stockY,apply_ite full,
    full_zero,stake_all,full_add,full_pair,zero_add]

theorem supplyB_eq : p.supplyB.useAll = p.pathB p.reference := by
  unfold Groups.useAll supplyB pathB reference rowBlock colBlock
  simp only [apply_ite full,full_shift,Guard.full_stockX,Guard.full_stockY,
    full_zero,stake_all,full_add,full_pair,zero_add]

theorem aReg {i : ℕ} (h : i ≤ p.f) : Regular p.g p.L p.L p.P (p.AX i,p.AY i) :=
  p.chain.edge _ (by show 2*i ≤ _; omega)

theorem bReg {i : ℕ} (h : i < p.f) : Regular p.g p.L p.L p.P (p.BY i,p.BX (i+1)) :=
  p.chain.edge _ (by show 2*i+1 ≤ _; omega)

structure Sized (v : Margins) : Prop where
  A : ∀ i ≤ p.f, Tile (v.ax i) (v.ay i) p.L p.L
  B : ∀ i < p.f, Tile (v.bx (i+1)) (v.byCol i) p.L p.L

theorem ref_size : p.Sized p.reference :=
  ⟨fun _ hi => (p.aReg hi).tile,fun _ hi => (p.bReg hi).tile.symm⟩

structure Distributed (v : Margins) : Prop extends p.Sized v where
  first : v.ax 0 = full (p.AX 0)
  last : v.ay p.f = full (p.AY p.f)
  X : ∀ i, 0 < i → i ≤ p.f → Share (p.AX i) (p.BX i) (v.ax i) (v.bx i)
  Y : ∀ i < p.f, Share (p.AY i) (p.BY i) (v.ay i) (v.byCol i)

end Plan
end BDR.Lower
