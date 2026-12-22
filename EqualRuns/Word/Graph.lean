import EqualRuns.Word.Linear

/-!
The least mean weight of a cycle in the de Bruijn graph B_r, the paper's
a_r. The vertices are the words of r bits, and an edge leads from
x_0 … x_{r-1} to x_1 … x_r. Its weight is the number of later matches of
its first letter, the number of j with 1 ≤ j ≤ r and x_j = x_0.
-/
namespace EqualRuns.Word.Graph
variable {n r t : Int}

/-- A walk visits the vertex v i 0, …, v i (r-1) at time i. Other
coordinates have no meaning. -/
abbrev Walk := Int → Int → Bool

/-- v is a closed walk of length n in B_r. -/
structure Valid (v : Walk) (r n : Int) : Prop where
  closed : ∀ i j, 0 ≤ j → j < r → v (i+n) j = v i j
  edge : ∀ i j, 0 ≤ j → j+1 < r → v (i+1) j = v i (j+1)

/-- The vertices at the times 0, …, n-1 are different, so v is a cycle. -/
def Simple (v : Walk) (r n : Int) :=
  ∀ i j, 0 ≤ i → i < j → j < n → ∃ k, 0 ≤ k ∧ k < r ∧ v i k ≠ v j k

/-- The sum of the weights of the edges at the times 0, …, n-1. -/
def cost (v : Walk) (r n : Int) := span (fun i => span (fun j => same (v i 0) (v (i+1) j)) 0 r) 0 n

/-- The walk along a word. -/
def view (f : Tape) : Walk := fun i j => f (i+j)

variable {v : Walk}

theorem read (path : Valid v r n) {j : Int} (lo : 0 ≤ j) (hi : j < r) (i : Int) : v i j = v (i+j) 0 := by
  refine climb (P := fun j => j < r → ∀ i, v i j = v (i+j) 0) lo (fun _ i => by rw [Int.add_zero]) ?_ hi i
  intro x a _ ih h i
  rw [← path.edge i x a h,ih (by omega),show i+1+x = i+(x+1) by omega]

theorem ident (path : Valid v r n) (rad : 0 < r) (pos : 0 < n) : cost v r n = pairs (fun i => v i 0) n r := by
  refine congr (by omega) fun i _ _ => ?_
  have move := shift (fun k => same (v i 0) (v (i+k) 0)) 0 r 1
  refine Eq.trans (congr (by omega) fun j lo hi => ?_) move
  rw [read path lo hi,show i+1+j = i+(j+1) by omega]

/-- The minimum mean weight of a cycle in B_r is z = price r t / (2t), where
t is the least positive integer with 2t(t+1) ≥ r(r+1). No closed walk has a
smaller mean, and the walk along the word of equal runs of length t is a
cycle of length 2t that attains it. -/
theorem minimum (rad : 0 < r) : ∃ t, Root r t ∧ (∀ s, 0 < s → r*(r+1) ≤ 2*s*(s+1) → t ≤ s) ∧
    Valid (view (blocks t)) r (2*t) ∧ Simple (view (blocks t)) r (2*t) ∧
    cost (view (blocks t)) r (2*t) = price r t ∧
    ∀ n v, Valid v r n → 0 < n → price r t*n ≤ 2*t*cost v r n := by
  obtain ⟨t,root,least⟩ := choose rad
  have t0 := root.positive; have short := root.short
  have path : Valid (view (blocks t)) r (2*t) :=
    ⟨fun i j _ _ => by unfold view; rw [show i+2*t+j = i+j+2*t by omega,repeats],
      fun i j _ _ => by unfold view; rw [show i+1+j = i+(j+1) by omega]⟩
  refine ⟨t,root,least,path,fun i j lo lt hi => ?_,?_,fun n v path pos => ?_⟩
  · unfold view
    by_cases inside : j < t
    · exact ⟨t-j,by omega,by omega,by rw [low (by omega) (by omega),high (by omega) (by omega)]; decide⟩
    by_cases middle : i < t
    · exact ⟨0,by omega,by omega,by rw [low (by omega) (by omega),high (by omega) (by omega)]; decide⟩
    refine ⟨2*t-j,by omega,by omega,?_⟩
    rw [high (by omega) (by omega),show j+(2*t-j) = 0+2*t by omega,repeats,low (by omega) (by omega)]
    decide
  · rw [ident path rad (by omega),← attain root]
    unfold view; simp only [Int.add_zero]
  · rw [ident path rad pos]
    exact allPeriods root (fun i => path.closed i 0 (Int.le_refl 0) rad) pos

end EqualRuns.Word.Graph
