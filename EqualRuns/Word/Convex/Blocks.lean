import EqualRuns.Word.Pairs

/-!
The word of equal runs of length R and its cost, for a radius r with
r/2 < R ≤ r.
-/
namespace EqualRuns.Word
variable {R r i : Int}

/-- The word of equal runs of length R, the paper's 0^R 1^R repeated. -/
def blocks (R i : Int) : Bool := decide (i % (2*R) < R)

theorem repeats (R : Int) : Period (2*R) (blocks R) := by
  intro i
  unfold blocks
  rw [show i+2*R=i+1*(2*R) by omega,Int.add_mul_emod_self_right]

theorem low (lo : 0 ≤ i) (hi : i < R) : blocks R i = true := by
  unfold blocks
  rw [Int.emod_eq_of_lt lo (by omega)]
  exact decide_eq_true hi

theorem high (lo : R ≤ i) (hi : i < 2*R) : blocks R i = false := by
  unfold blocks
  rw [Int.emod_eq_of_lt (by omega) hi]
  exact decide_eq_false (by omega)

theorem alt (pos : 0 < R) (i : Int) : blocks R (i+R) = !(blocks R i) := by
  have lo := Int.emod_nonneg i (show 2*R ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos i (show 0 < 2*R by omega)
  unfold blocks
  rw [← Int.emod_add_emod]
  by_cases l : i % (2*R) < R
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp [l]; omega
  · rw [show i%(2*R)+R = i%(2*R)-R+1*(2*R) by omega,Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by omega) (by omega)]
    simp [l]; omega

/-- Position i of a run finds in its window the i earlier positions of its run
and, if they do not fill the window, r-R-i positions of the run before the
last. -/
theorem blocksBehind (short : R ≤ r) (double : r < 2*R) (lo : 0 ≤ i) (hi : i < R) :
    behind (blocks R) r i = max i (r-R) := by
  unfold behind
  rw [low lo hi,join _ (show i-r ≤ max (i-r) (-R) by omega) (by omega),
    join _ (show max (i-r) (-R) ≤ 0 by omega) lo,ones,vanish,ones]
  · omega
  · exact lo
  · intro j a b; rw [low a (by omega)]; rfl
  · omega
  · intro j a b; rw [← repeats,high (by omega) (by omega)]; rfl
  · omega
  · intro j a b; rw [← repeats,low (by omega) (by omega)]; rfl

theorem behindHalf (pos : 0 < R) (r i : Int) : behind (blocks R) r (i+R) = behind (blocks R) r i := by
  have both (x y : Bool) : same (!x) (!y) = same x y := by cases x <;> cases y <;> decide
  unfold behind
  rw [show i+R-r = i-r+R by omega,← shift]
  simp only [alt pos,both]

namespace Convex
open Lean.Grind
variable {α : Type} [CommRing α]

/-- The cost of one period of a word f of period n: the sum of φ(b_i). -/
def paid (φ : Int → α) (f : Tape) (r n : Int) : α := span (fun i => φ (behind f r i)) 0 n

/-- The paper's Φ(R), the cost of one run of R positions when all runs have
length R. -/
def runCost (φ : Int → α) (r R : Int) : α := span (fun j => φ (max j (r-R))) 0 R

theorem blocksPaid (φ : Int → α) (short : R ≤ r) (double : r < 2*R) :
    paid φ (blocks R) r (2*R) = 2*runCost φ r R := by
  have half : span (fun i => φ (behind (blocks R) r i)) 0 R = runCost φ r R :=
    congr (by omega) fun i lo hi => by rw [blocksBehind short double lo hi]
  have other := shift (fun i => φ (behind (blocks R) r i)) 0 R R
  simp only [behindHalf (show 0 < R by omega),half,Int.zero_add] at other
  unfold paid
  rw [show 2*R = R+R by omega,join _ (show 0 ≤ R by omega) (by omega),half,← other]
  grind

end Convex
end EqualRuns.Word
