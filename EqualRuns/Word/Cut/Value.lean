import EqualRuns.Word.Pairs

/-!
The number of cut pairs of a word, run by run, and sums over equal parts.
Both serve the cycle and the path.
-/
namespace EqualRuns.Word.Cut
variable {r a c q u v y m n O P Q : Int}

/-- Twice the paper's T(r-a): the pairs of positions within r of each other
that lie across two places at distance a, counted twice. -/
def gap (r a : Int) : Int := max 0 (r-a)*(max 0 (r-a)+1)

theorem gapNonneg (r a : Int) : 0≤gap r a := Int.mul_nonneg (by omega) (by omega)
theorem gapIn (le : a≤r+1) : gap r a=(r-a)*(r-a+1) := by
  unfold gap
  by_cases e : a≤r
  · rw [Int.max_eq_right (by omega)]
  · rw [show a=r+1 by omega,show r-(r+1)=-1 by omega]; decide
theorem gapOut (ge : r≤a) : gap r a=0 := by
  unfold gap; rw [Int.max_eq_left (by omega)]; decide
theorem gapStep (r a : Int) : gap r (a+1)=gap r a-2*max 0 (r-a) := by
  by_cases e : a≤r
  · rw [gapIn (show a+1≤r+1 by omega),gapIn (show a≤r+1 by omega),Int.max_eq_right (by omega)]; grind
  · rw [gapOut (by omega),gapOut (by omega),Int.max_eq_left (by omega)]; rfl

/-- The product of two consecutive integers is not negative. -/
theorem consecutive (x : Int) : 0≤x*(x+1) := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h (by omega)
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- The graph of gap lies above each of its chords of length one. -/
theorem gapConvex (r q a : Int) : gap r q+(a-q)*(gap r (q+1)-gap r q)≤gap r a := by
  rw [gapStep]
  unfold gap
  generalize hu : max 0 (r-a)=u
  generalize hw : max 0 (r-q)=w
  have sq := consecutive (u-w)
  have k : 0≤w*(a-q-(w-u)) := by
    by_cases z : w=0
    · rw [z]; simp
    · exact Int.mul_nonneg (by omega) (by omega)
  grind

theorem slope (c r : Int) (uv : u≤v) :
    2*span (fun y => max 0 (c+r-y)) u v=gap r (u-c)-gap r (v-c) := by
  refine climb (P := fun v => 2*span (fun y => max 0 (c+r-y)) u v=gap r (u-c)-gap r (v-c)) uv (by simp) ?_
  intro v lo _ ih
  have := gapStep r (v-c)
  rw [show v-c+1=v+1-c by omega,show r-(v-c)=c+r-v by omega] at this
  rw [last _ lo]; omega

/-- Twice the number of pairs within r between a run of length a and the next
run, of length c. -/
def pay (r a c : Int) : Int := gap r 0-gap r a-gap r c+gap r (a+c)

/-- The sum over consecutive runs of the lengths c 0, …, c m, sorted by run. -/
theorem payAll (c : Int → Int) (r : Int) (mp : 1≤m) :
    span (fun i => pay r (c (i-1)) (c i)) 1 (m+1)=
      m*gap r 0-gap r (c 0)-gap r (c m)-2*span (fun i => gap r (c i)) 1 m+
        span (fun i => gap r (c (i-1)+c i)) 1 (m+1) := by
  have back : span (fun i => gap r (c (i-1))) 1 (m+1)=span (fun i => gap r (c i)) 0 m := by
    have := shift (fun i => gap r (c i)) 1 (m+1) (-1)
    rwa [show (1:Int)+ -1=0 by rfl,Int.add_neg_cancel_right] at this
  unfold pay
  rw [Word.add,Word.sub,Word.sub,constant _ (by omega),back,first _ (show (0:Int)<m by omega),
    last (fun i => gap r (c i)) mp,Int.add_sub_cancel,Int.zero_add]
  omega

/-- The positions from O to P-1 are a run and those from P to Q-1 are the next
one. If g y j is 1 for a cut pair and 0 for any other, then the pairs of a
position y of the second run and one of the r positions j before it contain at
least those between the two runs. There are no others if the positions before O
and within r of P have the color of y. -/
theorem across {g : Int → Int → Int} (pos : ∀ y j, 0≤g y j) (rad : 0≤r) (OP : O≤P) (PQ : P≤Q)
    (one : ∀ y j, P≤y → y<Q → O≤j → j<P → g y j=1) (zero : ∀ y j, P≤y → y<Q → P≤j → j<y → g y j=0) :
    pay r (P-O) (Q-P)≤2*span (fun y => span (g y) (y-r) y) P Q ∧
    ((∀ y j, P≤y → y<Q → P-r≤j → j<O → g y j=0) →
      2*span (fun y => span (g y) (y-r) y) P Q=pay r (P-O) (Q-P)) := by
  have e : pay r (P-O) (Q-P)=2*span (fun y => max 0 (P+r-y)-max 0 (O+r-y)) P Q := by
    rw [Word.sub,Int.mul_sub,slope _ _ PQ,slope _ _ PQ,Int.sub_self]
    unfold pay
    rw [show P-O+(Q-P)=Q-O by omega]; omega
  have each (y : Int) (l : P≤y) (h : y<Q) :
      span (g y) (y-r) y=span (g y) (y-r) (max (y-r) O)+(max 0 (P+r-y)-max 0 (O+r-y)) := by
    let v := max (y-r) P
    rw [join (g y) (show y-r≤max (y-r) O by omega) (show max (y-r) O≤y by omega),
      join (g y) (show max (y-r) O≤v by omega) (show v≤y by omega),
      ones (g y) (show max (y-r) O≤v by omega) fun j a c => one y j l h (by omega) (by omega),
      vanish (g y) (show v≤y by omega) fun j a c => zero y j l h (by omega) c]
    omega
  rw [e]
  refine ⟨?_,fun far => ?_⟩
  · have := mono (f := fun y => max 0 (P+r-y)-max 0 (O+r-y)) (g := fun y => span (g y) (y-r) y) PQ fun y l h => by
      have := nonneg (a := y-r) (b := max (y-r) O) fun j _ _ => pos y j
      rw [each y l h]; omega
    omega
  · rw [congr PQ fun y l h => (each y l h).trans (by
      rw [vanish (g y) (by omega) fun j a c => far y j l h (by omega) (by omega),Int.zero_add])]

/-- The sum of g over the equal parts of n into m: n%m of them are n/m+1 and
the others are n/m. -/
def equal (g : Int → Int) (n m : Int) : Int := (m-n%m)*g (n/m)+n%m*g (n/m+1)

/-- The equal parts of n into m, in the order in which the first i of them have
the sum ⌊in/m⌋. -/
theorem partLen (mp : 0<m) (n i : Int) : (i+1)*n/m=i*n/m+n/m ∨ (i+1)*n/m=i*n/m+n/m+1 := by
  have e := Int.emod_add_mul_ediv n m
  have lo := Int.emod_nonneg n (show m≠0 by omega)
  have hi := Int.emod_lt_of_pos n mp
  have a := Int.ediv_le_ediv mp (show i*n+m*(n/m)≤(i+1)*n by rw [Int.add_mul]; omega)
  have b := Int.ediv_le_ediv mp (show (i+1)*n≤i*n+m*(n/m+1) by rw [Int.add_mul,Int.mul_add]; omega)
  rw [Int.add_mul_ediv_left _ _ (by omega)] at a b
  omega

/-- If the graph of g lies above its chords of length one, then the equal
parts have the least sum. -/
theorem equalLe {g : Int → Int} (convex : ∀ q a, g q+(a-q)*(g (q+1)-g q)≤g a) (l : Int → Int) (le : a≤c) :
    equal g (span l a c) (c-a)≤span (fun i => g (l i)) a c ∧
    ((∀ i, l i=span l a c/(c-a) ∨ l i=span l a c/(c-a)+1) →
      equal g (span l a c) (c-a)=span (fun i => g (l i)) a c) := by
  generalize hI : span l a c=I
  generalize hq : I/(c-a)=q
  have e : equal g I (c-a)=span (fun i => g q+(g (q+1)-g q)*(l i-q)) a c := by
    have := Int.emod_add_mul_ediv I (c-a)
    rw [Word.add,constant _ le,scale,Word.sub,constant _ le,hI]
    unfold equal
    rw [hq] at this ⊢
    grind
  rw [e]
  refine ⟨mono le fun i _ _ => by rw [Int.mul_comm]; exact convex q (l i),fun two => congr le fun i _ _ => ?_⟩
  rcases two i with h | h <;> rw [h] <;> grind

end EqualRuns.Word.Cut
