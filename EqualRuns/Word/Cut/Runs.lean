import EqualRuns.Word.Cut.Index
import EqualRuns.Word.Cut.Value

/-!
The runs of a cyclic word, and its number of equal pairs as a sum over them.
-/
namespace EqualRuns.Word.Cut
variable {f : Tape} {n m r o i j x y s : Int} {p : Int → Int}

/-- Run i of f begins at the position p i, there are m runs in each period n,
and the color of run i is s times the parity of i. -/
structure Parts (f : Tape) (n m : Int) (p : Int → Int) (s : Int) : Prop where
  pos : 0<m
  grow : ∀ i, p i<p (i+1)
  wrap : ∀ i, p (i+m)=p i+n
  color : ∀ i x, p i≤x → x<p (i+1) → sign (f x)=s*alt i

theorem parts (c : Cyc f n o) : Parts f n (size f n) (spot c) (sign (f o)) where
  pos := sizePos c.per c.pos c.cut
  grow := fun i => c.spotLt (by omega)
  wrap := c.spotPeriod
  color := fun i x lo hi => by
    have a := c.key.1 lo
    have b : ¬i+1≤rank f o x := fun h => by have := c.key.2 h; omega
    rw [signRank f o x,show rank f o x=i by omega]

/-- Twice the paper's κ(a). -/
def fee (r a : Int) : Int := a*(a-1)+(r-a)*(r-a+1)

theorem feeGap (rad : 0≤r) (a : Int) : 2*r*a-gap r 0+2*gap r a≤fee r a ∧
    (a≤r+1 → 2*r*a-gap r 0+2*gap r a=fee r a) := by
  rw [gapIn (show 0≤r+1 by omega)]
  have eq (h : a≤r+1) : 2*r*a-(r-0)*(r-0+1)+2*gap r a=fee r a := by
    rw [gapIn h]; unfold fee; grind
  refine ⟨?_,eq⟩
  by_cases h : a≤r+1
  · exact Int.le_of_eq (eq h)
  · have := consecutive (a-r-1)
    rw [gapOut (by omega)]; unfold fee; grind

/-- fee lies above its chords of length one. -/
theorem feeConvex (r q a : Int) : fee r q+(a-q)*(fee r (q+1)-fee r q)≤fee r a := by
  have := consecutive (a-q-1); unfold fee; grind

/-- The sum of fee over the equal parts of n into m. For even m ≤ n it is at
least twice the number of equal pairs in the word with m equal runs (`upper`),
with equality for the best m (`exact`). -/
def cost (r n m : Int) : Int := equal (fee r) n m

namespace Parts
variable (w : Parts f n m p s)
include w

theorem alike (h : (i-j)%2=0) (hx : p i≤x ∧ x<p (i+1)) (hy : p j≤y ∧ y<p (j+1)) : same (f x) (f y)=1 := by
  have := sameAt (w.color i x hx.1 hx.2) (w.color j y hy.1 hy.2)
  unfold alt at this; omega

theorem sizes : span (fun i => p (i+1)-p i) 1 (m+1)=n := by
  rw [telescope _ (by have := w.pos; omega),Int.add_comm m,w.wrap]; omega

/-- Equal runs have the least sum. -/
theorem sum (r : Int) : cost r n m≤span (fun i => fee r (p (i+1)-p i)) 1 (m+1) ∧
    ((∀ i, p (i+1)-p i=n/m ∨ p (i+1)-p i=n/m+1) → cost r n m=span (fun i => fee r (p (i+1)-p i)) 1 (m+1)) := by
  have := equalLe (feeConvex r) (fun i => p (i+1)-p i) (show 1≤m+1 by have := w.pos; omega)
  rwa [w.sizes,Int.add_sub_cancel] at this

/-- Twice the number of equal pairs is at most the sum of fee over the runs.
The two are equal if no run is longer than r+1 and no two consecutive runs
are together shorter than r. -/
theorem value (per : Period n f) (pos : 0<n) (rad : 0≤r) :
    2*pairs f n r≤span (fun i => fee r (p (i+1)-p i)) 1 (m+1) ∧
    ((∀ i, p i+r≤p (i+2)) → (∀ i, p (i+1)-p i≤r+1) →
      2*pairs f n r=span (fun i => fee r (p (i+1)-p i)) 1 (m+1)) := by
  have mp := w.pos
  have site (y : Int) : span (fun j => 1-same (f y) (f j)) (y-r) y=r-behind f r y := by
    rw [Word.sub,constant _ (by omega)]; unfold behind; omega
  -- the cut pairs whose later position lies in run i
  have run (i : Int) : pay r (p i-p (i-1)) (p (i+1)-p i)≤2*span (fun y => r-behind f r y) (p i) (p (i+1)) ∧
      (p (i-2)+r≤p i → 2*span (fun y => r-behind f r y) (p i) (p (i+1))=pay r (p i-p (i-1)) (p (i+1)-p i)) := by
    have g := w.grow (i-1); have c := w.color (i-1); have c' := w.color (i-2)
    rw [Int.sub_add_cancel] at g c; rw [show i-2+1=i-1 by omega] at c'
    have a := across (r := r) (g := fun y j => 1-same (f y) (f j)) (O := p (i-1)) (P := p i) (Q := p (i+1))
      (fun y j => by have := range (f y) (f j); omega) rad (Int.le_of_lt g) (Int.le_of_lt (w.grow i))
      (fun y j a b d e => by have := sameAt (w.color i y a b) (c j d e); unfold alt at this; omega)
      (fun y j a b d e => by have := sameAt (w.color i y a b) (w.color i j d (by omega)); unfold alt at this; omega)
    simp only [site] at a
    exact ⟨a.1,fun far => a.2 fun y j a b d e => by
      have := sameAt (w.color i y a b) (c' j (by omega) e); unfold alt at this; omega⟩
  have total : 2*(r*n)-2*pairs f n r=span (fun i => 2*span (fun y => r-behind f r y) (p i) (p (i+1))) 1 (m+1) := by
    rw [scale,←pieces _ (by omega) fun i _ _ => w.grow i,Int.add_comm m,w.wrap,
      cycle pos (f := fun y => r-behind f r y) (fun y => by dsimp only; rw [behindPeriod per]),Word.sub,
      constant _ (by omega),behindPairs rad pos per,Int.sub_zero,Int.mul_comm r]; omega
  have pays := payAll (fun i => p (i+1)-p i) r (show 1≤m by omega)
  simp only [Int.sub_add_cancel] at pays
  have fees : span (fun i => 2*r*(p (i+1)-p i)-gap r 0+2*gap r (p (i+1)-p i)) 1 (m+1)=
      2*(r*n)-m*gap r 0+2*span (fun i => gap r (p (i+1)-p i)) 1 (m+1) := by
    rw [Word.add,Word.sub,scale (2*r),scale 2,constant _ (by omega),w.sizes,Int.add_sub_cancel,Int.mul_assoc]
  have ends : p (m+1)-p m=p (0+1)-p 0 := by
    have a := w.wrap 0; have b := w.wrap (0+1)
    rw [Int.zero_add] at a; rw [show (0:Int)+1+m=m+1 by omega] at b; omega
  rw [ends] at pays
  rw [last (fun i => gap r (p (i+1)-p i)) (show 1≤m by omega),ends] at fees
  constructor
  · have a := mono (show 1≤m+1 by omega) fun i _ _ => (run i).1
    have b := mono (show 1≤m+1 by omega) fun i _ _ => (feeGap rad (p (i+1)-p i)).1
    have := nonneg (a := 1) (b := m+1) fun i _ _ => gapNonneg r (p i-p (i-1)+(p (i+1)-p i))
    omega
  · intro two cap
    have a := congr (show 1≤m+1 by omega) fun i _ _ => (run i).2 (by
      have := two (i-2); rwa [Int.sub_add_cancel] at this)
    have b := congr (show 1≤m+1 by omega) fun i _ _ => (feeGap rad (p (i+1)-p i)).2 (cap i)
    have := vanish (fun i => gap r (p i-p (i-1)+(p (i+1)-p i))) (show 1≤m+1 by omega) fun i _ _ => gapOut (by
      have := two (i-1); rw [show i-1+2=i+1 by omega] at this; omega)
    omega

end Parts
end EqualRuns.Word.Cut
