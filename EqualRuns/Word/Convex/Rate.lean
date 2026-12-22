import EqualRuns.Word.Convex.Minimum

/-!
Theorem 1 in the form of Conjecture 22 of arXiv 2612.24304. A step costs c(m),
where m = p-b counts the disagreements with the last p positions, and c never
rises. The cost there, c(m) = -log((1-α)/2 + αm/p), is of this kind.
-/
namespace EqualRuns.Word.Convex
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
open Lean.Grind

variable {α : Type} [CommRing α]

/-- The numerator of formula (45) there; the denominator is R. -/
def rate (c : Int → α) (p R : Int) : α := span c (p-R+1) R + ((p-R+1 : Int):α)*c R

/-- Every run length in the range gives a word with mean cost rate/R. -/
theorem candidate (c : Int → α) {p R : Int} (lo : p/2+1 ≤ R) (hi : R ≤ p) :
    Period (2*R) (blocks R) ∧ paid (fun b => c (p-b)) (blocks R) p (2*R) = 2*rate c p R := by
  refine ⟨repeats R,?_⟩
  rw [blocksPaid _ hi (by omega)]
  unfold runCost rate
  rw [join _ (show 0 ≤ p-R+1 by omega) (by omega),
    congr (g := fun _ => c R) (by omega) fun j _ _ => by dsimp only; rw [show p-max j (p-R) = R by omega],
    flat _ (by omega),
    congr (g := fun j => c (p-j)) (by omega) fun j _ _ => by rw [show max j (p-R) = j by omega],
    reverse c (by omega) p,show p-(p-R+1)+1 = R by omega,Int.sub_zero]
  grind

variable [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]

/-- For one R with p/2 < R ≤ p, no periodic word has a mean cost below
rate/R, and the word of equal runs of length R attains it. -/
theorem balanced {c : Int → α} {p : Int} (size : 1 ≤ p) (fall : ∀ m, 0 ≤ m → m < p → c (m+1) ≤ c m) :
    ∃ R, p/2+1 ≤ R ∧ R ≤ p ∧ paid (fun b => c (p-b)) (blocks R) p (2*R) = 2*rate c p R ∧
      ∀ (f : Tape) (n : Int), 0 < n → Period n f →
        (n:α)*rate c p R ≤ (R:α)*paid (fun b => c (p-b)) f p n := by
  obtain ⟨R,lo,hi,all⟩ := minimum (φ := fun b => c (p-b)) size fun v a b => by
    have := fall (p-v-1) (by omega) (by omega)
    rwa [show p-v-1+1 = p-v by omega,show p-v-1 = p-(v+1) by omega] at this
  have value := (candidate c lo hi).2
  refine ⟨R,lo,hi,value,fun f n pos per => ?_⟩
  have := all f n pos per
  rw [value,show 2*R = R+R by omega,Ring.intCast_add] at this
  grind

end EqualRuns.Word.Convex
