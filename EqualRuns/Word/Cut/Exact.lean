import EqualRuns.Word.Cut.Close

/-!
The least number of equal pairs within r in a cyclic word of any period
n > 2r, and with it the maximum cut of the r-th power of the n-cycle.
-/
namespace EqualRuns.Word.Cut
variable {f : Tape} {n m r a b i x : Int}

/-- The even integers m with 2 ≤ m ≤ 2n/(r+1). -/
structure Fit (r n m : Int) : Prop where
  even : m%2=0
  low : 2≤m
  high : m*(r+1)≤2*n

/-- The word of period n with m equal runs. Run i ends at the position
⌊(i+1)n/m⌋ and has color 1 if i is even. -/
def balanced (n m : Int) : Tape := fun x => decide ((m*x-1)/n%2=0)

theorem balancedParts (np : 0<n) (mp : 0<m) (ev : m%2=0) (mn : m≤n) :
    Period n (balanced n m) ∧ Parts (balanced n m) n m (fun i => i*n/m+1) 1 := by
  have run (i x : Int) : i*n/m+1≤x ↔ i≤(m*x-1)/n := by
    rw [Int.le_ediv_iff_mul_le np]
    have := Int.ediv_lt_iff_lt_mul (a := i*n) (b := x) mp
    rw [Int.mul_comm x] at this
    omega
  refine ⟨fun x => ?_,⟨mp,fun i => ?_,fun i => ?_,fun i x lo hi => ?_⟩⟩
  · unfold balanced
    rw [show m*(x+n)-1=m*x-1+m*n by grind,Int.add_mul_ediv_right _ _ (by omega)]
    congr 1; apply propext; omega
  · have := partLen mp n i; have := (Int.le_ediv_iff_mul_le (a := 1) (b := n) mp).2 (by omega)
    omega
  · rw [Int.add_mul,Int.mul_comm m n,Int.add_mul_ediv_right _ _ (by omega)]; omega
  · have a := (run i x).1 lo
    have b := run (i+1) x
    unfold balanced
    rw [show (m*x-1)/n=i by omega,signEven,Int.one_mul]

/-- For every even number m of runs up to n, the word with m equal runs has at
most half of cost r n m equal pairs. -/
theorem upper (np : 0<n) (rad : 0≤r) (mp : 0<m) (ev : m%2=0) (mn : m≤n) :
    Period n (balanced n m) ∧ 2*pairs (balanced n m) n r≤cost r n m := by
  obtain ⟨per,w⟩ := balancedParts np mp ev mn
  exact ⟨per,by rw [(w.sum r).2 fun i => by have := partLen mp n i; omega]; exact (w.value per np rad).1⟩

/-- No run is longer than r+1. -/
theorem runCap (calm : ∀ x, near f r x≤r) (rad : 0<r) (one : ∀ x y, a≤x → x<b → a≤y → y<b → same (f x) (f y)=1) :
    b-a≤r+1 := by
  apply Int.le_of_not_gt; intro long
  have w := window f (Int.le_of_lt rad) (a+1)
  rw [join _ (show a+1-r≤a by omega) (by omega),
    ones _ (show a≤a+1+r+1 by omega) fun j l h => one (a+1) j (by omega) (by omega) l (by omega)] at w
  have := nonneg (a := a+1-r) (b := a) fun j _ _ => (range (f (a+1)) (f j)).1
  have := calm (a+1)
  omega

theorem someCut (calm : ∀ x, near f r x≤r) (rad : 0<r) : ∃ a, splitAt f a := by
  apply Classical.byContradiction; intro no
  have eq (x : Int) (lo : 0≤x) : f x=f 0 := piece lo fun j _ _ h => no ⟨j,h⟩
  have := runCap calm rad (a := 0) (b := r+2) fun x y l _ l' _ => by rw [eq x l,eq y l',self]
  omega

/-- A selected word: no run is longer than r+1, any two consecutive runs sum
to at least r, and on average to at least r+1. -/
theorem regime {top : Nat} (best : Pick n r top f) (large : n≤top) (rad : 0<r) (wide : 2*r<n) :
    ∃ m p s, Parts f n m p s ∧ Fit r n m ∧ (∀ i, p (i+1)-p i≤r+1) ∧ ∀ i, p i+r≤p (i+2) := by
  have calm := calm best.start (show r<n by omega) (Int.le_of_lt rad)
  obtain ⟨o,cut⟩ := someCut calm rad
  have c : Cyc f n o := ⟨best.start.1,by omega,cut⟩
  have w := parts c
  have t := tight c (Int.le_of_lt rad) wide large best
  have mp := w.pos; have ev := t.even
  have cap (i : Int) : spot c (i+1)-spot c i≤r+1 :=
    runCap calm rad fun x y a b d e => w.alike (i := i) (j := i) (by omega) ⟨a,b⟩ ⟨d,e⟩
  obtain ⟨q,rest⟩ := t.thin
  have more (i : Int) (lo : q<i) (hi : i<q+size f n) : spot c i+r+1≤spot c (i+2) := by
    apply Int.le_of_not_gt; intro lt
    have := c.key.1 (show spot c (i+2)≤spot c i+r by omega)
    have := rest i lo hi
    unfold fore at this; omega
  have eq : spot c q+r≤spot c (q+2) := by
    have a := more (q-1+size f n) (by omega) (by omega)
    rw [show q-1+size f n+2=q+1+size f n by omega,w.wrap,w.wrap] at a
    have b := more (q+1) (by omega) (by omega)
    rw [show q+1+2=q+3 by omega] at b
    exact close w best.start rad wide q (by omega) b cap
  refine ⟨size f n,spot c,_,w,⟨ev,by omega,?_⟩,cap,everywhere (a := q) mp (fun i => ?_) fun i lo hi => ?_⟩
  · -- twice the period is the sum over all pairs of consecutive runs
    have sum := telescope (fun i => spot c (i+1)+spot c i) (show q≤q+size f n by omega)
    have low := mono (f := fun _ => r+1) (g := fun i => spot c (i+1+1)+spot c (i+1)-(spot c (i+1)+spot c i))
      (show q+1≤q+size f n by omega) fun i lo hi => by
        have := more i (by omega) hi; rw [show i+1+1=i+2 by omega]; omega
    rw [first _ (by omega),show q+size f n+1=q+1+size f n by omega,w.wrap,w.wrap,show q+1+1=q+2 by omega] at sum
    rw [constant _ (by omega),show q+size f n-(q+1)=size f n-1 by omega,Int.sub_mul] at low
    have par := Int.mul_emod (size f n) (r+1) 2
    rw [ev,Int.zero_mul,Int.zero_emod] at par
    omega
  · rw [show i+size f n+2=i+2+size f n by omega,w.wrap,w.wrap]; omega
  · by_cases z : i=q
    · rw [z]; exact eq
    · have := more i (by omega) hi; omega

/-- The least number of equal pairs within r in a word of period n > 2r is half
of cost r n m, for some even m with 2 ≤ m ≤ 2n/(r+1). No even m' with
2 ≤ m' ≤ n costs less, and for each one that costs as little, the word with m'
equal runs has this least number of equal pairs. -/
theorem exact (rad : 0<r) (wide : 2*r<n) :
    ∃ m, Fit r n m ∧ (∀ f, Period n f → cost r n m≤2*pairs f n r) ∧
      ∀ m', m'%2=0 → 2≤m' → m'≤n → cost r n m≤cost r n m' ∧
        (cost r n m'=cost r n m → Period n (balanced n m') ∧ 2*pairs (balanced n m') n r=cost r n m') := by
  have np : 0<n := by omega
  obtain ⟨f,best⟩ := pick (r := r) np n.toNat
  obtain ⟨m,p,s,w,fit,cap,two⟩ := regime best (by omega) rad wide
  have low (g : Tape) (per : Period n g) : cost r n m≤2*pairs g n r := by
    have := best.start.2 g per
    have := (w.value best.start.1 np (Int.le_of_lt rad)).2 two cap
    have := (w.sum r).1
    omega
  refine ⟨m,fit,low,fun m' ev two le => ?_⟩
  obtain ⟨per,le⟩ := upper np (Int.le_of_lt rad) (by omega) ev le
  have := low _ per
  exact ⟨by omega,fun eq => ⟨per,by omega⟩⟩

/-- Theorem 1 of the paper on cuts. The r-th power of the n-cycle has r*n
edges, so a word f cuts r*n - pairs f n r of them, and twice a maximum cut is
2*r*n - cost r n m for the best m. -/
theorem maximumCut (rad : 0<r) (wide : 2*r<n) :
    ∃ m, Fit r n m ∧ (∀ f, Period n f → 2*(r*n-pairs f n r)≤2*r*n-cost r n m) ∧
      ∀ m', m'%2=0 → 2≤m' → m'≤n → cost r n m≤cost r n m' ∧
        (cost r n m'=cost r n m →
          Period n (balanced n m') ∧ 2*(r*n-pairs (balanced n m') n r)=2*r*n-cost r n m') := by
  obtain ⟨m,fit,low,best⟩ := exact rad wide
  have a : 2*r*n=2*(r*n) := Int.mul_assoc _ _ _
  exact ⟨m,fit,fun g ok => by have := low g ok; omega,fun m' ev two le =>
    ⟨(best m' ev two le).1,fun eq => by
      have := (best m' ev two le).2 eq; exact ⟨this.1,by omega⟩⟩⟩

end EqualRuns.Word.Cut
