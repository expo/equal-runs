import EqualRuns.Word.Cut.Flip

/-!
Move a set of boundaries of a cyclic word one step right, and the same set
one step left. The two changes in the number of equal pairs at each
distance add to a sum over pairs of boundaries.
-/
namespace EqualRuns.Word.Cut
variable {f p : Tape} {n r k i j : Int}

def sign (x : Bool) : Int := if x then 1 else -1
def bit (x : Bool) : Int := if x then 1 else 0

theorem square (x : Bool) : sign x * sign x = 1 := by cases x <;> decide

theorem double (x y : Bool) : 2*same x y = 1 + sign x*sign y := by
  cases x <;> cases y <;> decide

/-- The boundaries in p move right: the position at each one changes color. -/
def right (f p : Tape) (i : Int) : Bool := xor (f i) (p i)
/-- The boundaries in p move left: the position before each one changes color. -/
def left (f p : Tape) (i : Int) : Bool := xor (f i) (p (i+1))

theorem rightPeriod (per : Period n f) (perP : Period n p) : Period n (right f p) := by
  intro i; unfold right; rw [per,perP]

theorem leftPeriod (per : Period n f) (perP : Period n p) : Period n (left f p) := by
  intro i; unfold left; rw [per,show i+n+1=i+1+n by omega,perP]

/-- Second difference at distance k, as a sum over positions. -/
def term (f p : Tape) (k i : Int) : Int :=
  -(bit (p i)+bit (p (i+k))-2*(bit (p i)*bit (p (i+k)))) *
    (sign (f i)*sign (f (i+k)) + sign (f (i-1))*sign (f (i+k-1)))

/-- One pair of positions and the pair just before it. -/
theorem moves (f p : Tape) (k i : Int) :
    same (right f p i) (right f p (i+k)) + same (left f p (i-1)) (left f p (i-1+k)) =
      same (f i) (f (i+k)) + same (f (i-1)) (f (i-1+k)) + term f p k i := by
  unfold right left term
  rw [Int.sub_add_cancel,show i-1+k+1=i+k by omega,show i+k-1=i-1+k by omega]
  generalize f i=x; generalize f (i+k)=y; generalize f (i-1)=z; generalize f (i-1+k)=w
  generalize p i=u; generalize p (i+k)=v
  revert x y z w u v; decide

theorem second (per : Period n f) (perP : Period n p) (pos : 0<n) (k : Int) :
    lag (right f p) n k + lag (left f p) n k = 2*lag f n k + span (term f p k) 0 n := by
  have back {g : Tape} (h : Period n g) :
      span (fun i => same (g (i-1)) (g (i-1+k))) 0 n = lag g n k := slide pos (samePeriod h k) (-1)
  have := congr (Int.le_of_lt pos) fun i _ _ => moves f p k i
  rw [add,add,add,back per,back (leftPeriod per perP)] at this
  unfold lag at *; omega

/-- A run starts at position a. -/
def splitAt (f : Tape) (a : Int) := f (a-1) ≠ f a

/-- A stretch in which no run starts has one color. -/
theorem piece (ij : i≤j) (solid : ∀ x, i<x → x≤j → ¬splitAt f x) : f j = f i := by
  refine climb (P := fun x => f x = f i) ij rfl fun x lo hi ih => ?_
  have now := solid (x+1) (by omega) (by omega)
  unfold splitAt at now
  rw [Int.add_sub_cancel] at now
  exact (Classical.byContradiction now : f x=f (x+1)).symm.trans ih

theorem split (h : splitAt f i) : sign (f (i-1)) = -sign (f i) := by
  unfold splitAt at h
  revert h
  generalize f (i-1)=x; generalize f i=y
  cases x <;> cases y <;> decide

theorem flat (h : ¬splitAt f i) : f (i-1) = f i := Classical.byContradiction h

/-- Every element of p is a boundary. -/
def Cuts (f p : Tape) := ∀ i, p i = true → splitAt f i

/-- Both positions separate the set: the two are boundaries and only one moves. -/
def Apart (f p : Tape) (i k : Int) := splitAt f i ∧ splitAt f (i+k) ∧ p i ≠ p (i+k)

theorem idle (cuts : Cuts f p) (no : ¬Apart f p i k) : term f p k i = 0 := by
  unfold term
  by_cases a : p i = p (i+k)
  · rw [a]; cases p (i+k) <;> simp [bit]
  by_cases b : p i = true
  · have c := cuts i b
    have d : ¬splitAt f (i+k) := fun d => no ⟨c,d,a⟩
    rw [split c,flat d]
    grind
  · have b' : p (i+k) = true := by revert a b; cases p i <;> cases p (i+k) <;> decide
    have c := cuts _ b'
    have d : ¬splitAt f i := fun d => no ⟨d,c,a⟩
    rw [split c,flat d]
    grind

theorem opposite (yes : Apart f p i k) (ne : f i ≠ f (i+k)) : term f p k i = 2 := by
  obtain ⟨a,b,c⟩ := yes
  unfold term
  rw [split a,split b]
  revert c ne
  generalize p i=x; generalize p (i+k)=y; generalize f i=u; generalize f (i+k)=v
  cases x <;> cases y <;> cases u <;> cases v <;> decide

/-- Cost of one moved boundary against the r positions after and before it. -/
def load (f p : Tape) (r i : Int) : Int :=
  bit (p i)*((1-sign (f i)*sign (f (i+r)))+(1+sign (f i)*sign (f (i-1-r)))) +
    4*span (fun k => bit (p i)*bit (p (i+k))*(sign (f i)*sign (f (i+k)))) 1 (r+1)

theorem total (per : Period n f) (perP : Period n p) (cuts : Cuts f p) (pos : 0<n)
    (rad : 0≤r) :
    pairs (right f p) n r + pairs (left f p) n r = 2*pairs f n r + span (load f p r) 0 n := by
  -- the summand splits into the part of the first position, of the second and of both
  let A k i := bit (p i)*(sign (f i)*(sign (f (i+k-1))-sign (f (i+k))))
  let B k i := bit (p i)*(sign (f i)*(sign (f (i-k-1))-sign (f (i-k))))
  let C k i := bit (p i)*bit (p (i+k))*(sign (f i)*sign (f (i+k)))
  have one (k : Int) : span (term f p k) 0 n = span (fun i => A k i + B k i + 4*C k i) 0 n := by
    have perB : Period n (B k) := by
      intro i
      simp only [B]
      rw [show i+n-k-1=i-k-1+n by omega,show i+n-k=i-k+n by omega,perP,per,per,per]
    rw [add,add,← slide pos perB k,← add,← add]
    refine congr (by omega) fun i _ _ => ?_
    simp only [A,B,C,term]
    have a := fun h => split (cuts i h); have b := fun h => split (cuts (i+k) h)
    revert a b
    cases p i <;> cases p (i+k) <;> simp [bit] <;> grind
  have site (i : Int) : span (fun k => A k i + B k i + 4*C k i) 1 (r+1) = load f p r i := by
    have a := telescope (fun k => -(bit (p i)*(sign (f i)*sign (f (i+k-1))))) (show 1 ≤ r+1 by omega)
    have b := telescope (fun k => bit (p i)*(sign (f i)*sign (f (i-k)))) (show 1 ≤ r+1 by omega)
    have e : bit (p i)*(sign (f i)*sign (f (i-1))) = -bit (p i) := by
      by_cases a : p i = true
      · rw [split (cuts i a),Int.mul_neg,square]; omega
      · have a : p i = false := by simpa using a
        rw [a]; simp [bit]
    have s := square (f i)
    rw [add,add,scale 4,congr (g := fun k => -(bit (p i)*(sign (f i)*sign (f (i+(k+1)-1))))
      - -(bit (p i)*(sign (f i)*sign (f (i+k-1))))) (by omega) (fun k _ _ => by
        grind),a,
      congr (g := fun k => bit (p i)*(sign (f i)*sign (f (i-(k+1))))
        - bit (p i)*(sign (f i)*sign (f (i-k)))) (by omega) (fun k _ _ => by
        grind),b]
    unfold load
    grind
  rw [← congr (Int.le_of_lt pos) fun i _ _ => site i,
    ← exchange (fun k i => A k i + B k i + 4*C k i) 1 (r+1) 0 n (by omega),
    ← congr (show 1 ≤ r+1 by omega) fun k _ _ => one k,cross _ _ _ pos,cross _ _ _ pos,cross _ _ _ pos,
    ← add,← scale,← add]
  exact congr (by omega) fun k _ _ => second per perP pos k

end EqualRuns.Word.Cut
