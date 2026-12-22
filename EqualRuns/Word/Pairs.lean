import EqualRuns.Word.Sum

/-!
Binary words and their equal pairs. A word is a function on all integers;
a word of period n is one that `Period n` holds for.
-/
namespace EqualRuns.Word

abbrev Tape := Int → Bool

def same (x y : Bool) : Int := if x=y then 1 else 0

theorem range (x y : Bool) : 0 ≤ same x y ∧ same x y ≤ 1 := by unfold same; split <;> omega

@[simp] theorem self (x : Bool) : same x x = 1 := by simp [same]

theorem other (x y : Bool) : same (!x) y = 1 - same x y := by
  cases x <;> cases y <;> decide

theorem symm (x y : Bool) : same x y = same y x := by
  cases x <;> cases y <;> decide

/-- The number of distances k from 1 to r at which position i+k has the bit of
position i. -/
def ahead (f : Tape) (r i : Int) := span (fun k => same (f i) (f (i+k))) 1 (r+1)

/-- The paper's b_i: the number of the r positions before i that have its bit. -/
def behind (f : Tape) (r i : Int) := span (fun j => same (f i) (f j)) (i-r) i

/-- The paper's W_r(f) for a word f of period n: the number of pairs (i,k) with
0 ≤ i < n, 1 ≤ k ≤ r and equal bits at i and i+k. -/
def pairs (f : Tape) (n r : Int) := span (ahead f r) 0 n

variable {n r : Int} {f : Tape}

theorem behindRange (f : Tape) (rad : 0 ≤ r) (i : Int) : 0 ≤ behind f r i ∧ behind f r i ≤ r := by
  have := mono (g := fun _ => (1:Int)) (show i-r ≤ i by omega) fun j _ _ => (range (f i) (f j)).2
  rw [constant _ (by omega)] at this
  exact ⟨nonneg fun _ _ _ => (range _ _).1,by unfold behind; omega⟩

theorem behindPeriod (per : Period n f) (r : Int) : Period n (behind f r) := by
  intro i
  unfold behind
  rw [show i+n-r=i-r+n by omega,← shift]
  simp only [per _]

/-- The equal pairs, one distance at a time. -/
theorem cross (f : Tape) (n r : Int) (pos : 0 < n) :
    pairs f n r = span (fun k => span (fun i => same (f i) (f (i+k))) 0 n) 1 (r+1) :=
  exchange (fun i k => same (f i) (f (i+k))) 0 n 1 (r+1) (by omega)

theorem samePeriod (per : Period n f) (k : Int) : Period n fun i => same (f i) (f (i+k)) := by
  intro i
  dsimp only
  rw [show i+n+k=i+k+n by omega,per,per]

/-- A sum over the pairs of a position i of a period and one of the r positions
before it, taken from the later end and from the earlier end. -/
theorem recount {c : Int → Int → Int} (pos : 0 < n) (rad : 0 ≤ r) (per : ∀ i j, c (i+n) (j+n) = c i j) :
    span (fun i => span (c i) (i-r) i) 0 n = span (fun j => span (fun i => c i j) (j+1) (j+r+1)) 0 n := by
  refine climb (P := fun r => span (fun i => span (c i) (i-r) i) 0 n =
      span (fun j => span (fun i => c i j) (j+1) (j+r+1)) 0 n) rad
    (congr (by omega) fun i _ _ => by rw [Int.sub_zero,Int.add_zero,nil,nil]) fun r _ _ ih => ?_
  rw [congr (g := fun i => c i (i-(r+1)) + span (c i) (i-r) i) (by omega) fun i _ _ => by
      rw [first _ (by omega),show i-(r+1)+1=i-r by omega],
    congr (f := fun j => span (fun i => c i j) (j+1) (j+(r+1)+1))
      (g := fun j => span (fun i => c i j) (j+1) (j+r+1) + c (j+(r+1)) j) (by omega) fun j _ _ => by
        rw [← Int.add_assoc,last _ (by omega)],
    add,add,ih,← slide pos (fun i => by rw [show i+n-(r+1)=i-(r+1)+n by omega,per]) (r+1)]
  simp only [Int.add_sub_cancel]; omega

/-- Counting each pair from its later end shows that W_r is the sum of the b_i. -/
theorem behindPairs (rad : 0 ≤ r) (pos : 0 < n) (per : Period n f) :
    span (behind f r) 0 n = pairs f n r := by
  refine (recount (c := fun i j => same (f i) (f j)) pos rad fun i j => by rw [per,per]).trans
    (congr (by omega) fun j _ _ => ?_)
  rw [show j+1=1+j by omega,show j+r+1=r+1+j by omega,← shift]
  exact congr (by omega) fun k _ _ => by rw [symm,Int.add_comm]

end EqualRuns.Word
