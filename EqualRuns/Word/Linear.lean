import EqualRuns.Word.Convex.Minimum

/-!
The linear cost φ(b) = b, Corollary 5 of the paper: the least mean number
of equal pairs at distances 1 to r.
-/
namespace EqualRuns.Word
variable {n r t R : Int} {f : Tape}

/-- The paper's 2tz. -/
def price (r t : Int) := t*(t-1)+(r-t)*(r-t+1)

/-- For r ≥ 1, t is the least positive integer with 2t(t+1) ≥ r(r+1). If
equality holds then t+1 gives the same mean, and it is allowed as well. -/
structure Root (r t : Int) : Prop where
  radius : 0 < r
  positive : 0 < t
  lower : 2*(t-1)*t ≤ r*(r+1)
  upper : r*(r+1) ≤ 2*t*(t+1)

/-- The least positive t with 2t(t+1) ≥ r(r+1) is such a t. -/
theorem choose (rad : 0 < r) : ∃ t, Root r t ∧ ∀ s, 0 < s → r*(r+1) ≤ 2*s*(s+1) → t ≤ s := by
  have := Int.mul_pos rad (show 0 < r+1 by omega)
  obtain ⟨t,⟨t0,upper⟩,low⟩ := least (p := fun t => 0 < t ∧ r*(r+1) ≤ 2*t*(t+1)) (u := 0)
    ⟨r,rad,by grind⟩ fun _ h => Int.le_of_lt h.1
  refine ⟨t,⟨rad,t0,Int.le_of_not_gt fun h => ?_,upper⟩,fun s s0 h => low s ⟨s0,h⟩⟩
  by_cases one : t = 1
  · subst one; omega
  · have := low (t-1) ⟨by omega,by rw [Int.sub_add_cancel]; omega⟩
    omega

theorem Root.short (root : Root r t) : t ≤ r := by
  obtain ⟨r0,_,lower,_⟩ := root
  apply Int.le_of_not_gt; intro h
  have := Int.mul_le_mul (show 2*r ≤ 2*(t-1) by omega) (show r+1 ≤ t by omega) (by omega) (by omega)
  have := Int.mul_pos r0 (show 0 < r+1 by omega)
  grind

theorem Root.double (root : Root r t) : r < 2*t := by
  obtain ⟨r0,t0,_,upper⟩ := root
  apply Int.lt_of_not_ge; intro h
  have := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ t+1 by omega)
  have := Int.mul_lt_mul_of_pos_left (show t+1 < r+1 by omega) r0
  omega

theorem linearCost (short : R ≤ r) (double : r < 2*R) :
    2*Convex.runCost (fun b => b) r R = price r R := by
  have := climb (a := r-R) (P := fun x => 2*span (fun j => max j (r-R)) 0 x = x*(x-1)+(r-R)*(r-R+1))
    (show r-R ≤ R by omega) ?_ ?_
  · exact this
  · rw [congr (g := fun _ => r-R) (by omega) fun j _ _ => by omega,constant _ (by omega)]; grind
  · intro x lo _ ih
    rw [last _ (by omega),show max x (r-R) = x by omega]; grind

/-- No word of period n has fewer than zn equal pairs, z = price r t / (2t). -/
theorem allPeriods (root : Root r t) (per : Period n f) (pos : 0 < n) :
    price r t*n ≤ 2*t*pairs f n r := by
  obtain ⟨r0,t0,lower,upper⟩ := root
  obtain ⟨R,lo,hi,all⟩ := Convex.minimum (r := r) (φ := fun b : Int => b) (by omega) fun v _ _ => by dsimp only; omega
  have h : n*Convex.paid (fun b => b) (blocks R) r (2*R) ≤ 2*R*span (behind f r) 0 n := all f n pos per
  rw [Convex.blocksPaid _ hi (by omega),linearCost hi (by omega),behindPairs (by omega) pos per] at h
  have gap : 0 ≤ (R-t)*(2*R*t-r*(r+1)) := by
    rcases Int.lt_trichotomy R t with lt | eq | gt
    · have := Int.mul_le_mul_of_nonneg_right (show 2*R ≤ 2*(t-1) by omega) (Int.le_of_lt t0)
      exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · rw [eq,Int.sub_self,Int.zero_mul]; exact Int.le_refl 0
    · have := Int.mul_le_mul_of_nonneg_left (show t+1 ≤ R by omega) (show 0 ≤ 2*t by omega)
      exact Int.mul_nonneg (by omega) (by grind)
  have better : price r R*t - price r t*R = (R-t)*(2*R*t-r*(r+1)) := by unfold price; grind
  have h1 := Int.mul_le_mul_of_nonneg_left (show price r t*R ≤ price r R*t by omega) (Int.le_of_lt pos)
  have h2 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt t0)
  exact Int.le_of_mul_le_mul_left (a := R) (by grind) (by omega)

/-- The word of equal runs of length t has mean exactly z. -/
theorem attain (root : Root r t) : pairs (blocks t) (2*t) r = price r t := by
  have := root.radius; have := root.positive
  rw [← behindPairs (by omega) (by omega) (repeats t),← linearCost root.short root.double]
  exact Convex.blocksPaid (fun b => b) root.short root.double

end EqualRuns.Word
