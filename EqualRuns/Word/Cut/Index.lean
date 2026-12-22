import EqualRuns.Word.Cut.Select
import EqualRuns.Word.Cut.Thin

/-!
Number the boundaries of a cyclic word. `rank x` counts the boundaries up
to x from a fixed one, and `spot i` is the place of boundary i.
-/
namespace EqualRuns.Word.Cut
variable {f : Tape} {n r o a b i j x y s : Int}

/-- 1 if a run starts at x, else 0. -/
def edge (f : Tape) (x : Int) : Int := 1-same (f (x-1)) (f x)

theorem edgeYes (h : splitAt f x) : edge f x = 1 := by
  unfold edge same; rw [ite_eq_right h]; rfl
theorem edgeNo (h : ¬splitAt f x) : edge f x = 0 := by
  unfold edge; rw [flat h,self]; rfl
theorem edgeRange (f : Tape) (x : Int) : 0≤edge f x ∧ edge f x≤1 := by
  have := range (f (x-1)) (f x); unfold edge; omega

/-- The number of boundaries after o and up to x, negative for x before o. -/
def rank (f : Tape) (o x : Int) : Int :=
  if o≤x then span (edge f) (o+1) (x+1) else -span (edge f) (x+1) (o+1)

/-- The number of boundaries in a period. -/
def size (f : Tape) (n : Int) : Int := span (edge f) 0 n

theorem rankSelf (f : Tape) (o : Int) : rank f o o = 0 := by
  unfold rank; rw [ite_eq_left (Int.le_refl _),nil]

theorem rankStep (f : Tape) (o x : Int) : rank f o x = rank f o (x-1) + edge f x := by
  unfold rank
  by_cases h : o≤x-1
  · rw [ite_eq_left h,ite_eq_left (by omega),last _ (by omega),Int.sub_add_cancel]
  · rw [ite_eq_right h,Int.sub_add_cancel,first (edge f) (show x<o+1 by omega)]
    by_cases e : o=x
    · rw [ite_eq_left (by omega),e,nil]; omega
    · omega

theorem rankMono (f : Tape) (o : Int) (le : x≤y) : rank f o x≤rank f o y :=
  climb (P := fun y => rank f o x≤rank f o y) le (Int.le_refl _) fun y _ _ ih => by
    have := rankStep f o (y+1); have := (edgeRange f (y+1)).1
    rw [Int.add_sub_cancel] at *; omega

theorem edgePeriod (per : Period n f) : Period n (edge f) := by
  intro x; unfold edge; rw [show x+n-1=x-1+n by omega,per,per]

theorem rankPeriod (per : Period n f) (pos : 0<n) (o x : Int) :
    rank f o (x+n) = rank f o x + size f n := by
  refine everyInt (P := fun x => rank f o (x+n) = rank f o x + size f n) (a := o) ?_ (fun x => ?_) x
  · rw [rankSelf]; unfold rank size
    rw [ite_eq_left (by omega),show o+n+1=o+1+n by omega,cycle pos (edgePeriod per),Int.zero_add]
  · have a := rankStep f o (x+1+n); have b := rankStep f o (x+1)
    rw [edgePeriod per,show x+1+n-1=x+n by omega] at a
    rw [Int.add_sub_cancel] at b
    omega

theorem signRank (f : Tape) (o x : Int) : sign (f x) = sign (f o)*alt (rank f o x) := by
  refine everyInt (P := fun x => sign (f x) = sign (f o)*alt (rank f o x)) (a := o) ?_ (fun x => ?_) x
  · rw [rankSelf]; exact (Int.mul_one _).symm
  · have s := rankStep f o (x+1); rw [Int.add_sub_cancel] at s
    by_cases c : splitAt f (x+1)
    · have t := split c; rw [Int.add_sub_cancel] at t
      rw [s,edgeYes c,t,altStep,Int.mul_neg]; omega
    · have t := flat c; rw [Int.add_sub_cancel] at t
      rw [s,edgeNo c,t,Int.add_zero]

theorem signs (f : Tape) (o x y : Int) :
    sign (f x)*sign (f y) = alt (rank f o y-rank f o x) := by
  rw [signRank f o x,signRank f o y,←altSub]
  have := square (f o)
  grind

/-- Positions of the runs i and j have the same color if i-j is even. -/
theorem sameAt (hx : sign (f x)=s*alt i) (hy : sign (f y)=s*alt j) : 2*same (f x) (f y)=1+alt (i-j) := by
  have u := square (f x); have v := altSquare i
  rw [double,←altSub i j,hy]; rw [hx] at u ⊢
  grind

theorem sizePos (per : Period n f) (pos : 0<n) (cut : splitAt f o) : 0<size f n := by
  have := single (fun i _ _ => (edgeRange f i).1) (Int.le_refl o) (show o<o+n by omega)
  rw [edgeYes cut,cycle pos (edgePeriod per)] at this
  exact this

theorem sizeEven (per : Period n f) (pos : 0<n) : size f n%2=0 := by
  have a := signs f 0 0 (0+n)
  rw [rankPeriod per pos,per,square] at a
  unfold alt at a
  omega

theorem spotExists (per : Period n f) (pos : 0<n) (cut : splitAt f o) (i : Int) :
    ∃ x, i≤rank f o x ∧ ∀ y, i≤rank f o y → x≤y := by
  have far (c : Int) : rank f o (o+c*n)=c*size f n := by
    rw [wraps (rankPeriod per pos o),rankSelf,Int.zero_add]
  have big (k : Nat) : (k:Int)≤k*size f n := by
    have := Int.mul_le_mul_of_nonneg_left (sizePos per pos cut) (Int.natCast_nonneg k); omega
  refine least (u := o+ -((i.natAbs+1:Nat):Int)*n)
    ⟨o+(i.natAbs:Int)*n,by have := big i.natAbs; rw [far]; omega⟩ fun x hx => ?_
  apply Int.le_of_not_gt; intro lt
  have := rankMono f o (Int.le_of_lt lt)
  have := big (i.natAbs+1)
  rw [far,Int.neg_mul] at *
  omega

/-- A cyclic word with at least one boundary. -/
structure Cyc (f : Tape) (n o : Int) : Prop where
  per : Period n f
  pos : 0<n
  cut : splitAt f o

noncomputable def spot (c : Cyc f n o) (i : Int) : Int := (spotExists c.per c.pos c.cut i).choose

namespace Cyc
variable (c : Cyc f n o)
include c

theorem key : spot c j≤x ↔ j≤rank f o x := by
  have h := (spotExists c.per c.pos c.cut j).choose_spec
  exact ⟨fun le => Int.le_trans h.1 (rankMono f o le),h.2 x⟩

theorem rankSpot (i : Int) : rank f o (spot c i) = i := by
  have a := c.key.1 (Int.le_refl (spot c i))
  have b : ¬ i≤rank f o (spot c i-1) := fun h => by have := c.key.2 h; omega
  have := rankStep f o (spot c i)
  have := (edgeRange f (spot c i)).2
  omega

theorem cutSpot (i : Int) : splitAt f (spot c i) := by
  apply Classical.byContradiction; intro h
  have a := rankStep f o (spot c i)
  rw [edgeNo h,c.rankSpot] at a
  have := c.key.2 (show i≤rank f o (spot c i-1) by omega)
  omega

theorem spotRank (cut : splitAt f x) : spot c (rank f o x) = x := by
  apply Int.le_antisymm (c.key.2 (Int.le_refl _))
  apply Int.le_of_not_gt; intro lt
  have a := c.key.1 (show spot c (rank f o x)≤x-1 by omega)
  have := rankStep f o x
  rw [edgeYes cut] at this
  omega

theorem spotPeriod (i : Int) : spot c (i+size f n) = spot c i+n := by
  have a := c.spotRank (x := spot c i+n) (by
    have := c.cutSpot i
    unfold splitAt at *
    rwa [show spot c i+n-1=spot c i-1+n by omega,c.per,c.per])
  rwa [rankPeriod c.per c.pos,c.rankSpot] at a

theorem spotLe (le : i≤j) : spot c i≤spot c j := c.key.2 (by rwa [c.rankSpot])

theorem spotLt (lt : i<j) : spot c i<spot c j :=
  Int.lt_of_not_ge fun h => by have := c.key.1 h; rw [c.rankSpot] at this; omega

/-- A sum over places that vanishes off the boundaries is a sum over boundaries. -/
theorem gather (h : Int → Int) (off : ∀ x, ¬splitAt f x → h x=0) (le : x≤y) :
    span h (x+1) (y+1) = span (fun i => h (spot c i)) (rank f o x+1) (rank f o y+1) := by
  refine climb (P := fun y => span h (x+1) (y+1) =
    span (fun i => h (spot c i)) (rank f o x+1) (rank f o y+1)) le (by rw [nil,nil]) fun y lo _ ih => ?_
  have s := rankStep f o (y+1); rw [Int.add_sub_cancel] at s
  have := rankMono f o lo
  rw [last _ (by omega : x+1≤y+1),ih]
  by_cases cut : splitAt f (y+1)
  · rw [edgeYes cut] at s
    rw [s,last _ (by omega : rank f o x+1≤rank f o y+1),←s,c.spotRank cut]
  · rw [edgeNo cut] at s
    rw [s,off _ cut,Int.add_zero,Int.add_zero]

end Cyc

noncomputable def fore (c : Cyc f n o) (r i : Int) : Int := rank f o (spot c i+r)
noncomputable def hind (c : Cyc f n o) (r j : Int) : Int := rank f o (spot c j-1-r)+1

theorem reach (c : Cyc f n o) (rad : 0≤r) (wide : 2*r<n) :
    Reach (size f n) (fore c r) (hind c r) where
  pos := sizePos c.per c.pos c.cut
  even := sizeEven c.per c.pos
  self := fun i => c.key.1 (by omega)
  link := by
    intro i j
    unfold fore hind
    rw [←c.key]
    have : ¬i≤rank f o (spot c j-1-r) ↔ ¬spot c i≤spot c j-1-r := by rw [c.key]
    omega
  wrap := by
    intro i
    unfold fore
    rw [c.spotPeriod,show spot c i+n+r=spot c i+r+n by omega,rankPeriod c.per c.pos]
  short := by
    intro i
    have a : spot c (fore c r i)≤spot c i+r := c.key.2 (Int.le_refl _)
    have b : spot c (fore c r (fore c r i))≤spot c (fore c r i)+r := c.key.2 (Int.le_refl _)
    apply Int.lt_of_not_ge; intro ge
    have := c.spotLe ge
    rw [c.spotPeriod] at this
    omega

theorem tight (c : Cyc f n o) (rad : 0≤r) (wide : 2*r<n) {top : Nat} (large : n≤top)
    (best : Pick n r top f) : Tight (size f n) (fore c r) (hind c r) where
  toReach := reach c rad wide
  cost := by
    intro s perS ⟨u,yes⟩ ⟨v,no⟩ a
    let p : Tape := fun x => decide (f (x-1)≠f x) && s (rank f o x)
    have off (x : Int) (h : ¬splitAt f x) : p x = false := by simp [p,flat h]
    have on {x : Int} (h : splitAt f x) : p x = s (rank f o x) := by simp [p,show f (x-1)≠f x from h]
    have at' (i : Int) : p (spot c i) = s i := by rw [on (c.cutSpot i),c.rankSpot]
    have perP : Period n p := fun x => by
      simp only [p]; rw [show x+n-1=x-1+n by omega,c.per,c.per,rankPeriod c.per c.pos,perS]
    have cuts : Cuts f p := fun x h => Classical.byContradiction fun g => by rw [off x g] at h; cases h
    have pos' : 0 < span (load f p r) 0 n := Int.lt_of_not_ge fun le =>
      stuck c.pos rad large best perP cuts ⟨spot c u,by rw [at',yes]⟩ ⟨spot c v,c.cutSpot v,by rw [at',no]⟩ le
    -- each load is twice the weight of its boundary
    have same (i : Int) : load f p r (spot c i) = 2*weigh (fore c r) (hind c r) s i := by
      have g := c.gather (x := spot c i) (y := spot c i+r)
        (fun x => bit (p (spot c i))*bit (p x)*(sign (f (spot c i))*sign (f x)))
        (fun x h => by rw [off x h]; simp [bit]) (by omega)
      have e := shift (fun x => bit (p (spot c i))*bit (p x)*(sign (f (spot c i))*sign (f x))) 1 (r+1) (spot c i)
      rw [show 1+spot c i=spot c i+1 by omega,show r+1+spot c i=spot c i+r+1 by omega,g,c.rankSpot] at e
      simp only [Int.add_comm _ (spot c i),at',signs f o,c.rankSpot] at e
      rw [congr (g := fun j => bit (s i)*(bit (s j)*alt (j-i)))
        (by have := (reach c rad wide).self i; unfold fore at this; omega) (fun j _ _ => Int.mul_assoc _ _ _),scale] at e
      have o1 : 1-alt (rank f o (spot c i+r)-i) = 2*odd (fore c r i-i) := by
        unfold alt odd fore; omega
      have o2 : 1+alt (rank f o (spot c i-1-r)-i) = 2*odd (i-hind c r i) := by
        unfold alt odd hind; omega
      unfold load weigh
      simp only [at',signs f o,c.rankSpot]
      rw [e,o1,o2]; unfold fore
      simp only [Int.mul_add,Int.mul_left_comm _ (2:Int)]; omega
    have per2 : Period n (load f p r) := by
      intro x
      unfold load
      simp only [show ∀ k, x+n+k=x+k+n by intro k; omega,show x+n-1-r=x-1-r+n by omega,perP _,c.per _]
    have g := c.gather (x := spot c (a-1)) (y := spot c (a-1)+n) (load f p r)
      (fun x h => by unfold load; rw [off x h]; simp [bit,zeros]) (by omega)
    rw [show spot c (a-1)+n+1=spot c (a-1)+1+n by omega,cycle c.pos per2,rankPeriod c.per c.pos,c.rankSpot,
      show a-1+1=a by omega,show a-1+size f n+1=a+size f n by omega,
      congr (g := fun i => 2*weigh (fore c r) (hind c r) s i)
        (by have := sizePos c.per c.pos c.cut; omega) (fun i _ _ => same i),scale] at g
    omega

end EqualRuns.Word.Cut
