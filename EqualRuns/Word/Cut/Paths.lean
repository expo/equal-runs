import EqualRuns.Word.Cut.Nearby

/-!
The maximum cut of the r-th power of the path on n vertices.
-/
namespace EqualRuns.Word.Cut.Path
variable {f : Tape} {n r m d e v u I C : Int} {c : Int → Int}

/-- I is a sum of u positive integers. -/
def Splits (I u : Int) : Prop := (1≤u ∧ u≤I) ∨ (u=0 ∧ I=0)

/-- Twice the cut of a word with end runs e and d and u inner runs that are equal parts of the rest. -/
def plainWorth (r n u e d : Int) : Int := (u+1)*gap r 0-gap r e-gap r d-2*equal (gap r) (n-e-d) u
/-- Twice the cut of a word with the runs e, r-t, u equal parts of the rest, and t, where t = (r-e)/2. -/
def skewWorth (r n u e : Int) : Int :=
  (u+2)*gap r 0-2*(r*(r+1-e))+2*((r-e)*(r-e)/4)-2*equal (gap r) (n-r-e) u

/-- The candidates for twice the maximum cut: twice the numbers in the paper's
definitions of α and ξ. -/
def Value (r n v : Int) : Prop :=
  (∃ u e d, 1≤e ∧ 1≤d ∧ e≤d+1 ∧ d≤e+1 ∧ Splits (n-e-d) u ∧ v=plainWorth r n u e d) ∨
  (3≤r ∧ ∃ u e, 1≤e ∧ 3*e≤r+2 ∧ Splits (n-r-e) u ∧ v=skewWorth r n u e)

theorem partsExist (r : Int) (ok : Splits I u) :
    ∃ c : Int → Int, (∀ i, 1≤i → i<u+1 → 1≤c i) ∧ span c 1 (u+1)=I ∧
      span (fun i => gap r (c i)) 1 (u+1)=equal (gap r) I u := by
  rcases ok with ⟨u1,big⟩ | ⟨rfl,rfl⟩
  · have part := partLen (show 0<u by omega) I
    have q1 := (Int.le_ediv_iff_mul_le (a := 1) (b := I) (show 0<u by omega)).2 (by omega)
    have sum : span (fun i => (i+1)*I/u-i*I/u) 1 (u+1)=I := by
      rw [telescope (fun i => i*I/u) (by omega),Int.add_mul,Int.add_comm,Int.add_mul_ediv_left _ _ (by omega)]
      omega
    have eq := (equalLe (gapConvex r) (fun i => (i+1)*I/u-i*I/u) (show 1≤u+1 by omega)).2
    rw [sum,Int.add_sub_cancel] at eq
    exact ⟨_,fun i _ _ => by have := part i; omega,sum,(eq fun i => by have := part i; omega).symm⟩
  · exact ⟨fun _ => 1,by omega,by simp,by simp [equal]⟩

theorem quarter (x : Int) : x*x/4=x/2*(x-x/2) := by
  have h : x=2*(x/2) ∨ x=2*(x/2)+1 := by omega
  generalize x/2=y at h ⊢
  rcases h with h | h <;> subst h
  · rw [show 2*y*(2*y)=4*(y*y) by grind,Int.mul_ediv_cancel_left _ (by decide)]; grind
  · rw [show (2*y+1)*(2*y+1)=1+4*(y*(y+1)) by grind,Int.add_mul_ediv_left _ _ (by decide)]; grind

theorem quarterLe (x t : Int) : t*(x-t)≤x*x/4 := by
  have a := consecutive (x-2*t); have b := consecutive (2*t-x)
  grind

/-- The identity between values of T with which the paper on cuts evaluates its
second kind of word, twice, without the terms T(r). -/
theorem skewSum (er : e≤r) (d0 : 0≤d) (dr : d≤r) (ed : e≤d+1) :
    -gap r e-gap r d-2*gap r (r-d)+gap r (e+(r-d))= -2*(r*(r+1-e))+2*(d*(r-e-d)) := by
  rw [gapIn (show e≤r+1 by omega),gapIn (show d≤r+1 by omega),gapIn (show r-d≤r+1 by omega),
    gapIn (show e+(r-d)≤r+1 by omega)]
  grind

/-- A sum from 1 to m-1 with its first term x apart. -/
theorem headed (x : Int) (c g : Int → Int) (two : 2≤m) :
    span (fun i => g (if i=1 then x else c i)) 1 m=g x+span (fun i => g (c (i+1))) 1 (m-1) := by
  have s := shift (fun i => g (if i=1 then x else c i)) 1 (m-1) 1
  rw [Int.sub_add_cancel] at s
  rw [first _ (show (1:Int)<m by omega),ite_eq_left rfl,←s]
  congr 1; exact congr (by omega) fun i _ _ => by rw [ite_eq_right (by omega)]

/-- Each candidate is at most twice the cut of some word. -/
theorem reachedBy (rad : 0<r) (val : Value r n v) : ∃ f, v≤2*cut f n r := by
  rcases val with ⟨u,e,d,e1,d1,_,_,ok,rfl⟩ | ⟨r3,u,e,e1,e3,ok,rfl⟩ <;>
    obtain ⟨c,c1,cs,cg⟩ := partsExist r ok <;> unfold Splits at ok
  · obtain ⟨f,hf⟩ := build (n := n) (r := r) c (show 1≤u+1 by omega) e1 d1 c1 (by omega) (by omega)
    have := gapNonneg r (e+c 1)
    exact ⟨f,Int.le_trans (by unfold plainWorth; split <;> omega) hf⟩
  · have s1 := headed (r-(r-e)/2) (fun i => c (i-1)) id (show 2≤u+2 by omega)
    have s2 := headed (r-(r-e)/2) (fun i => c (i-1)) (gap r) (show 2≤u+2 by omega)
    simp only [Int.add_sub_cancel,id,show u+2-1=u+1 by omega] at s1 s2
    rw [cs] at s1; rw [cg] at s2
    obtain ⟨f,hf⟩ := build (n := n) (r := r) (d := (r-e)/2) (fun i => if i=1 then r-(r-e)/2 else c (i-1))
      (show 1≤u+2 by omega) e1 (by omega) (fun i lo hi => by
        split
        · omega
        · exact c1 _ (by omega) (by omega)) (by omega) (by omega)
    rw [s2,ite_eq_left (show 2≤u+2 by omega),ite_eq_left rfl] at hf
    have k := skewSum (r := r) (e := e) (d := (r-e)/2) (by omega) (by omega) (by omega) (by omega)
    exact ⟨f,Int.le_trans (by unfold skewWorth; rw [quarter]; omega) hf⟩

theorem halves (r e d : Int) : gap r ((e+d)/2)+gap r (e+d-(e+d)/2)≤gap r e+gap r d := by
  have g1 := gapConvex r ((e+d)/2) e; have g2 := gapConvex r ((e+d)/2) d
  have h : d=2*((e+d)/2)-e ∨ d=2*((e+d)/2)+1-e := by omega
  generalize (e+d)/2=q at *
  rcases h with h | h <;> subst h
  · grind
  · grind

/-- Without the terms for two runs, some candidate is at least as large. -/
theorem settle (mp : 1≤m) (e1 : 1≤e) (d1 : 1≤d) (c1 : ∀ i, 1≤i → i<m → 1≤c i) (sum : e+span c 1 m+d=n) :
    ∃ v, Value r n v ∧ m*gap r 0-gap r e-gap r d-2*span (fun i => gap r (c i)) 1 m≤v := by
  have low := mono (f := fun _ => 1) (g := c) mp c1
  rw [constant _ mp] at low
  have inner := (equalLe (gapConvex r) c mp).1
  have ends := halves r e d
  refine ⟨plainWorth r n (m-1) ((e+d)/2) (e+d-(e+d)/2),Or.inl ⟨m-1,_,_,by omega,by omega,by omega,by omega,?_,rfl⟩,?_⟩
  · by_cases z : m=1
    · subst z; right; simp at sum; omega
    · left; omega
  · unfold plainWorth
    rw [show n-(e+d)/2-(e+d-(e+d)/2)=span c 1 m by omega,Int.sub_add_cancel]; omega

/-- The case of a short first pair of runs. -/
theorem skew (rad : 0<r) (two : 2≤m) (e1 : 1≤e) (d1 : 1≤d) (dr : d≤r) (c1 : ∀ i, 1≤i → i<m → 1≤c i)
    (sum : e+span c 1 m+d=n) (short : e+c 1≤r-1)
    (value : C=m*gap r 0-gap r e-gap r d-2*span (fun i => gap r (c i)) 1 m+gap r (e+c 1))
    (top : ∀ f, 2*cut f n r≤C) : ∃ v, Value r n v ∧ C≤v := by
  have a1 := c1 1 (by omega) (by omega)
  have t1 := shift c 1 (m-1) 1; have t2 := shift (fun i => gap r (c i)) 1 (m-1) 1
  rw [Int.sub_add_cancel] at t1 t2
  have h1 := first c (show 1<m by omega); have h2 := first (fun i => gap r (c i)) (show 1<m by omega)
  have more (e d : Int) (e1 : 1≤e) (d1 : 1≤d) (sum : e+span c 1 m+d=n) :
      m*gap r 0-gap r e-gap r d-2*span (fun i => gap r (c i)) 1 m+gap r (e+c 1)≤C := by
    obtain ⟨f,hf⟩ := build c (show 1≤m by omega) e1 d1 c1 sum (Int.le_of_lt rad)
    have := top f; omega
  have step := gapStep r
  have p1 := step e; have p2 := step (d-1); have p3 := step (e+c 1)
  rw [Int.sub_add_cancel] at p2; rw [show e+c 1+1=e+1+c 1 by omega] at p3
  -- moving all boundaries one step
  have up : c 1+d≤r+1 := by
    by_cases z : d=1
    · omega
    · have := more (e+1) (d-1) (by omega) (by omega) (by omega); omega
  have down : r≤c 1+d := by
    have q2 := step d
    by_cases z : e=1
    · obtain ⟨f,hf⟩ := build (n := n) (r := r) (e := c 1) (d := d+1) (fun i => c (i+1)) (show 1≤m-1 by omega)
        a1 (by omega) (fun i lo hi => c1 (i+1) (by omega) (by omega)) (by omega) (by omega)
      have := top f
      have q1 := step 0; have q3 := step (c 1)
      have q := gapNonneg r (c 1+c (1+1))
      rw [show c 1+1=e+c 1 by omega] at q3; rw [show (0:Int)+1=e by omega] at q1
      have k : (m-1)*gap r 0=m*gap r 0-gap r 0 := by grind
      split at hf <;> omega
    · have := more (e-1) (d+1) (by omega) (by omega) (by omega)
      have q1 := step (e-1); have q3 := step (e-1+c 1)
      rw [Int.sub_add_cancel] at q1; rw [show e-1+c 1+1=e+c 1 by omega] at q3
      omega
  -- so the second run may be taken to be r minus the last one
  have ⟨e',d',e1',d1',dr',ha,ed,sum',value'⟩ : ∃ e' d', 1≤e' ∧ 1≤d' ∧ d'≤r ∧ c 1=r-d' ∧ e'≤d' ∧
      e'+span c 1 m+d'=n ∧
      C=m*gap r 0-gap r e'-gap r d'-2*span (fun i => gap r (c i)) 1 m+gap r (e'+c 1) := by
    by_cases z : c 1+d=r
    · exact ⟨e,d,e1,d1,dr,by omega,by omega,sum,value⟩
    · exact ⟨e+1,d-1,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  have k := skewSum (r := r) (e := e') (d := d') (by omega) (by omega) dr' (by omega)
  rw [h2,ha] at value'
  by_cases small : 3*e'≤r+2
  · have low := mono (f := fun _ => 1) (g := fun i => c (i+1)) (show 1≤m-1 by omega)
      fun i lo hi => c1 (i+1) (by omega) (by omega)
    rw [constant _ (by omega)] at low
    have inner := (equalLe (gapConvex r) (fun i => c (i+1)) (show 1≤m-1 by omega)).1
    have q := quarterLe (r-e') d'
    refine ⟨skewWorth r n (m-2) e',Or.inr ⟨by omega,m-2,e',e1',small,?_,rfl⟩,?_⟩
    · by_cases z : m=2
      · subst z; right; have : span c (1+1) 2=0 := nil c 2; omega
      · left; omega
    · unfold skewWorth
      rw [show n-r-e'=span (fun i => c (i+1)) 1 (m-1) by omega,Int.sub_add_cancel]
      rw [show m-1-1=m-2 by omega] at inner
      omega
  · have s1 := headed (r-(e'-1)) c id two; have s2 := headed (r-(e'-1)) c (gap r) two
    simp only [id] at s1
    obtain ⟨v,yes,le⟩ := settle (r := r) (n := n) (m := m) (e := e') (d := e'-1)
      (c := fun i => if i=1 then r-(e'-1) else c i) (by omega) e1' (by omega) (fun i lo hi => by
        split
        · omega
        · exact c1 i lo hi) (by omega)
    refine ⟨v,yes,Int.le_trans ?_ le⟩
    have k2 := skewSum (r := r) (e := e') (d := e'-1) (by omega) (by omega) (by omega) (by omega)
    rw [gapOut (show r≤e'+(r-(e'-1)) by omega)] at k2
    have pos : 0≤(d'-e'+1)*(d'+e'-1-(r-e')) := Int.mul_nonneg (by omega) (by omega)
    have eq : (e'-1)*(r-e'-(e'-1))-d'*(r-e'-d')=(d'-e'+1)*(d'+e'-1-(r-e')) := by grind
    omega

theorem mostCut {k : Nat} (best : Best n r k f) (rad : 0≤r) (rn : r≤n) (g : Tape) : 2*cut g n r≤2*cut f n r := by
  have := cutKept f rn rad; have := cutKept g rn rad
  have := best.start.2 g trivial; omega

/-- A best word has at most the cut of some candidate. -/
theorem bounded {top : Nat} (large : n≤top) (best : Best n r top f) (rad : 0<r) (wide : r+2≤n) :
    ∃ v, Value r n v ∧ 2*cut f n r≤v := by
  obtain ⟨m,b,s,w⟩ := rowsExist f (show 0<n by omega)
  have most := mostCut best (Int.le_of_lt rad) (by omega)
  have worth := w.worth (Int.le_of_lt rad)
  have num := w.num; have z0 := w.zero; have zt := w.top
  have mp : 1≤m := by
    apply Int.le_of_not_gt; intro z
    obtain rfl : m=0 := by omega
    have t := worth.2 fun i a c => by omega
    obtain ⟨g,hg⟩ := build (n := n) (r := r) (e := 1) (d := n-1) (m := 1) (fun _ => 1) (Int.le_refl _)
      (Int.le_refl _) (by omega) (fun i _ _ => Int.le_refl _) (by simp; omega) (by omega)
    have k := gapStep r 0; have := most g
    rw [ite_eq_right (by decide),gapOut (show r≤n-1 by omega)] at hg
    simp at t hg k
    omega
  obtain ⟨l,h,F,G,z⟩ := w.reaches r
  have shape := (roadOf large best w z rad (by omega)).shape mp
  have lz := z.l.2.2; have hz := z.h.2.2
  have near (i : Int) (lo : 1≤i) (hi : i<m) (e : F i=i+1) : b (i+1)≤b i+r ∧ (i+2≤m → b i+r+1≤b (i+2)) := by
    have k := (z.f i).2.2
    exact ⟨(k (i+1) (by omega) (by omega)).1 (by omega),fun q => by
      have := k (i+2) (by omega) q; omega⟩
  have mid : ∀ i, 1≤i → i+2≤m → b i+r≤b (i+2) := by
    rcases shape with ⟨all,_⟩ | ⟨l1,h1,o,o1,om,ho,all⟩ <;> intro i lo hi
    · have := (near i lo (by omega) (all i lo (by omega))).2 hi; omega
    · by_cases e : i=o
      · subst e
        have k := (z.f i).2.2
        rcases ho with ho | ⟨ho,_⟩
        · have := k (i+2) (by omega) hi; omega
        · refine closePath best.start w rad (by omega) lo hi (fun j a c => ?_)
            (fun j a c d => (near j a (by omega) (all j a (by omega) c)).2 d) ((lz 1 (by omega) mp).1 (by omega))
            (by have := lz 2 (by omega) (by omega); omega) (by have := hz m mp (Int.le_refl _); omega)
            ((hz (m-1) (by omega) (by omega)).1 (by omega))
          by_cases e : j=i
          · rw [e]; exact (k (i+1) (by omega) (by omega)).1 (by omega)
          · exact (near j a c (all j a c e)).1
      · have := (near i lo (by omega) (all i lo (by omega) e)).2 hi; omega
  have ends : (2≤l → h=m-1) ∧ (h≤m-2 → l=1) := by
    rcases shape with ⟨_,p⟩ | ⟨a,c,_⟩
    · exact p
    · exact ⟨fun _ => c,fun _ => a⟩
  have p := payAll (fun i => b (i+1)-b i) r mp
  simp only [Int.sub_add_cancel] at p
  rw [←worth.2 mid,Int.zero_add,z0,Int.sub_zero,zt] at p
  have pos (i : Int) (lo : 1≤i) (hi : i<m) : 1≤b (i+1)-b i := by
    have := w.grow i (by omega) (by omega); omega
  have e1 := w.inside (Int.le_refl 1) mp
  have d1 := w.inside mp (Int.le_refl m)
  have total : b 1+span (fun i => b (i+1)-b i) 1 m+(n-b m)=n := by rw [telescope _ mp]; omega
  -- two consecutive runs count only at an end where they are short
  have zero (i : Int) (lo : 1≤i) (hi : i<m+1) (left : i=1 → r≤b 2) (right : i=m → r≤n-b (m-1)) :
      gap r (b i-b (i-1)+(b (i+1)-b i))=0 := gapOut (by
    by_cases i1 : i=1
    · subst i1; rw [show (1:Int)-1=0 by rfl,z0]; exact (by omega : r≤b 1-0+(b 2-b 1))
    by_cases im : i=m
    · subst im; rw [zt]; omega
    · have := mid (i-1) (by omega) (by omega)
      rw [show i-1+2=i+1 by omega] at this; omega)
  by_cases left : b 2<r
  · have m2 : 2≤m := by
      apply Int.le_of_not_gt; intro q; rw [show (2:Int)=m+1 by omega,zt] at left; omega
    have := ends.1 ((lz 2 (by omega) m2).2 (by omega))
    have := hz m mp (Int.le_refl _); have := (hz (m-1) (by omega) (by omega)).1 (by omega)
    rw [oneTerm _ (Int.le_refl 1) (show 1<m+1 by omega) fun i lo hi ne => zero i lo hi (by omega) (by omega),
      show (1:Int)-1=0 by rfl,z0,Int.sub_zero] at p
    exact skew rad m2 e1.1 (by omega) (by omega) pos total (show b 1+(b 2-b 1)≤r-1 by omega) p most
  by_cases right : n-b (m-1)<r
  · -- the mirror image
    have m2 : 2≤m := by
      apply Int.le_of_not_gt; intro q; rw [show m-1=0 by omega,z0] at right; omega
    have := hz (m-1) (by omega) (by omega)
    have := (lz 1 (by omega) mp).1 (by omega)
    have r1 := reverse (fun i => b (i+1)-b i) mp m
    have r2 := reverse (fun i => gap r (b (i+1)-b i)) mp m
    rw [show m-m+1=1 by omega,Int.sub_add_cancel] at r1 r2
    rw [oneTerm _ mp (show m<m+1 by omega) fun i lo hi ne => zero i lo hi (by omega) (by omega),zt] at p
    refine skew (e := n-b m) (d := b 1) (c := fun i => b (m-i+1)-b (m-i)) rad m2 (by omega) e1.1 (by omega)
      (fun i lo hi => pos (m-i) (by omega) (by omega)) (by omega) ?_ ?_ most <;> rw [Int.sub_add_cancel]
    · omega
    · rw [r2,Int.add_comm (n-b m)]; omega
  · rw [vanish _ (show 1≤m+1 by omega) fun i lo hi => zero i lo hi (by omega) (by omega)] at p
    obtain ⟨v,yes,le⟩ := settle (r := r) (n := n) mp e1.1 (show 1≤n-b m by omega) pos total
    exact ⟨v,yes,by omega⟩

/-- The maximum cut of the r-th power of the path on n ≥ r+2 vertices: twice the
maximum is the largest candidate. -/
theorem maximumPath (rad : 0<r) (wide : r+2≤n) :
    ∃ v, Value r n v ∧ (∀ v', Value r n v' → v'≤v) ∧ (∀ f, 2*cut f n r≤v) ∧ ∃ f, 2*cut f n r=v := by
  obtain ⟨f,best⟩ := bestExists (n := n) (r := r) (by omega) n.toNat
  have most := mostCut best (Int.le_of_lt rad) (by omega)
  obtain ⟨v,yes,le⟩ := bounded (by omega) best rad wide
  obtain ⟨g,hg⟩ := reachedBy rad yes
  obtain rfl : v=2*cut f n r := by have := most g; omega
  exact ⟨_,yes,fun v' yes' => by
    obtain ⟨g',hg'⟩ := reachedBy rad yes'; have := most g'; omega,most,f,rfl⟩

/-! ### At most r+1 vertices: the complete graph -/

/-- If every two positions are within r, then each pair of positions of
opposite colors is cut. -/
theorem cutAll (f : Tape) (np : 0≤n) (rad : 0≤r) (big : n≤r+1) :
    cut f n r=span (fun x => bit (f x)) 0 n*(n-span (fun x => bit (f x)) 0 n) := by
  have site (y : Int) (y0 : 0≤y) (yr : y≤r) : opp f r y=
      if f y then y-span (fun x => bit (f x)) 0 y else span (fun x => bit (f x)) 0 y := by
    unfold opp
    rw [join _ (show y-r≤0 by omega) y0,vanish _ (show y-r≤0 by omega) fun j _ h => ite_eq_right (by omega),
      Int.zero_add]
    cases f y
    · exact congr y0 fun j l _ => by rw [ite_eq_left l]; cases f j <;> decide
    · rw [congr y0 (g := fun j => 1-bit (f j)) fun j l _ => by rw [ite_eq_left l]; cases f j <;> decide,
        Word.sub,constant _ y0]; simp
  rw [cutSites f np rad]
  refine climb (P := fun n => span (opp f r) 0 n=span (fun x => bit (f x)) 0 n*(n-span (fun x => bit (f x)) 0 n))
    np (by simp) fun y lo hi ih => ?_
  rw [last _ lo,last _ lo,ih,site y lo (by omega)]
  cases f y <;> simp only [bit,ite_true,Bool.false_eq_true,ite_false] <;> grind

/-- On at most r+1 vertices the r-th power of the path is complete, and the maximum cut is
the product of the two halves. -/
theorem completePath (np : 0≤n) (rad : 0≤r) (big : n≤r+1) :
    (∀ f, cut f n r≤n/2*(n-n/2)) ∧ ∃ f, cut f n r=n/2*(n-n/2) := by
  refine ⟨fun f => by rw [cutAll f np rad big,←quarter]; exact quarterLe _ _,fun x => decide (x<n/2),?_⟩
  rw [cutAll _ np rad big,join _ (show 0≤n/2 by omega) (show n/2≤n by omega),
    ones _ (show 0≤n/2 by omega) fun x _ h => by simp [bit,h],
    vanish _ (show n/2≤n by omega) fun x h _ => by simp [bit,show ¬x<n/2 by omega],Int.sub_zero,Int.add_zero]

end EqualRuns.Word.Cut.Path
