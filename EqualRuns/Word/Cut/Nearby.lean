import EqualRuns.Word.Cut.Worth

/-!
The exceptional pair of runs of a best word on a path sums to at least r.
-/
namespace EqualRuns.Word.Cut.Path
variable {f : Tape} {n r m i x y s u v o q : Int} {b : Int → Int}

/-- The sum of the colors in a window without its center. -/
theorem pullWindow (f : Tape) (n c : Int) (rad : 0≤r) :
    pull f n r c=span (tone f n) (c-r) (c+r+1)-tone f n c := by
  have a := shift (tone f n) 1 (r+1) c
  have e := reverse (tone f n) (show 1≤r+1 by omega) c
  simp only [Int.add_comm _ c] at a
  rw [show c+(r+1)=c+r+1 by omega] at a
  rw [show c-(r+1)+1=c-r by omega,Int.sub_add_cancel] at e
  unfold pull
  rw [Word.add,a,e,join (tone f n) (show c-r≤c by omega) (show c≤c+r+1 by omega),
    first (tone f n) (show c<c+r+1 by omega)]; omega

/-- No single change of color helps. -/
theorem calmPath (best : Best n r 0 f) (rad : 0≤r) (rn : r≤n) (lo : 0≤x) (hi : x<n) :
    tone f n x*pull f n r x≤0 := by
  let g : Tape := fun y => if y=x then !(f x) else f y
  have := energyFlip (f := f) (g := g) lo hi rad (ite_eq_left rfl) fun y ne => ite_eq_right ne
  have := keptEnergy f rad rn; have := keptEnergy g rad rn
  have := best.2 g trivial
  dsimp only at this; omega

/-- Two free positions of opposite colors cannot lie within r of each other. -/
theorem twoPath (best : Best n r 0 f) (rad : 0≤r) (rn : r≤n) (lo : 0≤x) (xy : x<y) (hi : y<n)
    (near : y-x≤r) (opp : tone f n x*tone f n y=-1) (fx : tone f n x*pull f n r x=0)
    (fy : tone f n y*pull f n r y=0) : False := by
  let g : Tape := fun z => if z=x then !(f x) else f z
  have gx : g x=!(f x) := ite_eq_left rfl
  have gz (z : Int) (ne : z≠x) : g z=f z := ite_eq_right ne
  have := energyFlip (f := f) (g := g) (n := n) (r := r) lo (by omega) rad gx gz
  have := keptEnergy f rad rn; have := keptEnergy g rad rn
  have bg : Best n r 0 g := ⟨trivial,fun h _ => by have := best.2 h trivial; dsimp only at *; omega⟩
  have c := calmPath bg rad rn (show 0≤y by omega) hi
  have same (z : Int) (ne : z≠x) : tone g n z=tone f n z := by unfold tone; rw [gz z ne]
  have flip : tone g n x=-tone f n x := by
    rw [toneIn lo (by omega),toneIn lo (by omega),gx]; cases f x <;> decide
  have d := oneTerm (fun z => tone f n z-tone g n z) (show y-r≤x by omega) (show x<y+r+1 by omega)
    fun z _ _ ne => by rw [same z ne,Int.sub_self]
  rw [Word.sub,flip] at d
  rw [pullWindow g n y rad,same y (by omega)] at c
  rw [pullWindow f n y rad] at fy
  generalize span (tone g n) _ _=S at *
  rw [show S=span (tone f n) (y-r) (y+r+1)-2*tone f n x by omega] at c
  grind

theorem altNext (s i : Int) : s*alt (i+1)=-(s*alt i) := by rw [altStep,Int.mul_neg]

namespace Rows
variable (w : Rows f n m b s)
include w

theorem block (lo : 0≤i) (hi : i≤m) (bu : b i≤u) (uv : u≤v) (vb : v≤b (i+1)) :
    span (tone f n) u v=(v-u)*(s*alt i) := by
  rw [congr uv fun x l h => w.toneAt lo hi (Int.le_trans bu l) (Int.lt_of_lt_of_le h vb),constant _ uv]

theorem unitAt (i : Int) : s*alt i=1 ∨ s*alt i=-1 := by
  have u := w.unit; have v := altSquare i
  have p : (s*alt i-1)*(s*alt i+1)=0 := by grind
  rcases Int.mul_eq_zero.1 p with h | h <;> omega

end Rows

/-- A sum of colors is at most the number of positions. -/
theorem toneMost (uv : u≤v) (qs : q=1 ∨ q=-1) : q*span (tone f n) u v≤v-u := by
  rw [←scale,←Int.mul_one (v-u),←constant 1 uv]
  refine mono uv fun i _ _ => ?_
  have : tone f n i=1 ∨ tone f n i=-1 ∨ tone f n i=0 := by unfold tone sign; repeat' split <;> simp
  rcases qs with h | h <;> rcases this with k | k | k <;> rw [h,k] <;> decide

/-- The exceptional pair, runs o and o+1, sums to at least r. If not, then the
position before it and the position after it are free. -/
theorem closePath (best : Best n r 0 f) (w : Rows f n m b s) (rad : 0<r) (rn : r≤n) (o1 : 1≤o) (om : o+2≤m)
    (short : ∀ i, 1≤i → i<m → b (i+1)≤b i+r) (far : ∀ i, 1≤i → i≠o → i+2≤m → b i+r+1≤b (i+2))
    (left1 : b 1≤r) (left2 : r<b 2) (right1 : n≤b m+r) (right2 : b (m-1)+r<n) :
    b o+r≤b (o+2) := by
  apply Int.le_of_not_gt; intro gap
  have calm := fun x => calmPath (x := x) best (by omega) rn
  have z0 := w.zero; have zt := w.top
  -- the lengths of the four runs around the pair
  have a0 : b (o-1)+r+1≤b (o+1) ∧ b o≤b (o-1)+r := by
    by_cases z : o=1
    · subst z; simp only [Int.sub_self,z0]; exact ⟨by rw [show (1:Int)+1=2 by omega]; omega,by omega⟩
    · have p := far (o-1) (by omega) (by omega) (by omega)
      have q := short (o-1) (by omega) (by omega)
      rw [show o-1+2=o+1 by omega] at p; rw [Int.sub_add_cancel] at q; exact ⟨p,q⟩
  have b0 : b (o+1)+r+1≤b (o+3) ∧ b (o+3)≤b (o+2)+r := by
    by_cases z : o+2=m
    · rw [show o+3=m+1 by omega,zt,z,show o+1=m-1 by omega]; omega
    · have p := far (o+1) (by omega) (by omega) (by omega)
      have q := short (o+2) (by omega) (by omega)
      rw [show o+1+2=o+3 by omega] at p; rw [show o+2+1=o+3 by omega] at q; exact ⟨p,q⟩
  have g1 := w.grow (o-1) (by omega) (by omega)
  have g2 := w.grow o (by omega) (by omega)
  have g3 := w.grow (o+1) (by omega) (by omega)
  have g4 := w.grow (o+2) (by omega) (by omega)
  have c0 := w.le (show (0:Int)≤0 by omega) (show 0≤o-1 by omega) (by omega)
  have cn := w.le (show 0≤o+3 by omega) (show o+3≤m+1 by omega) (by omega)
  -- and their colors
  have q1 := altNext s (o-1); have q2 := altNext s o; have q3 := altNext s (o+1)
  have B0 {u v} := w.block (i := o-1) (u := u) (v := v) (by omega) (by omega)
  have B1 := w.block (i := o) (by omega) (by omega) (Int.le_refl _) (Int.le_of_lt g2) (Int.le_refl _)
  have B2 := w.block (i := o+1) (by omega) (by omega) (Int.le_refl _) (Int.le_of_lt g3) (Int.le_refl _)
  have B3 {v} := w.block (i := o+2) (u := b (o+2)) (v := v) (by omega) (by omega) (Int.le_refl _)
  rw [Int.sub_add_cancel] at g1 q1 B0
  rw [show o+1+1=o+2 by omega] at g3 q3 B2
  rw [show o+2+1=o+3 by omega] at g4 B3
  have T0 := w.before o1 (by omega)
  have T3 := w.at' (show 1≤o+2 by omega) om
  have p1 := calm (b o-1) (by omega) (by omega)
  have p2 := calm (b (o+2)) (by omega) (by omega)
  have qs := w.unitAt o
  have out1 := toneMost (f := f) (n := n) (show b o-1-r≤b (o-1) by omega) qs
  have out2 := toneMost (f := f) (n := n) (show b (o+3)≤b (o+2)+r+1 by omega) (q := -(s*alt o)) (by omega)
  have e1 := pullWindow (r := r) f n (b o-1) (by omega)
  have e2 := pullWindow (r := r) f n (b (o+2)) (by omega)
  have J {u v t : Int} (p : u≤v) (q : v≤t) := join (tone f n) p q
  rw [show b o-1+r+1=b o+r by omega,J (show b o-1-r≤b (o-1) by omega) (by omega),J (Int.le_of_lt g1) (by omega),
    J (Int.le_of_lt g2) (by omega),J (Int.le_of_lt g3) (by omega),B0 (Int.le_refl _) (Int.le_of_lt g1) (Int.le_refl _),
    B1,B2,B3 (by omega) (by omega),T0] at e1
  rw [J (show b (o+2)-r≤b o by omega) (by omega),J (Int.le_of_lt g2) (by omega),J (Int.le_of_lt g3) (by omega),
    J (Int.le_of_lt g4) (by omega),B0 (by omega) (by omega) (Int.le_refl _),B1,B2,
    B3 (Int.le_of_lt g4) (Int.le_refl _),T3] at e2
  have : tone f n (b o-1)*pull f n r (b o-1)=0 ∧ tone f n (b (o+2))*pull f n r (b (o+2))=0 := by
    rw [e1,T0] at p1 ⊢; rw [e2,T3] at p2 ⊢
    generalize s*alt (o-1)=k0 at *; generalize s*alt (o+1)=k1 at *; generalize s*alt (o+2)=k2 at *
    generalize s*alt o=q at *
    subst q2; subst q3; obtain rfl : k0 = -q := by omega
    rcases qs with h | h <;> subst h <;> omega
  refine twoPath best (by omega) rn (x := b o-1) (y := b (o+2)) (by omega) (by omega) (by omega)
    (by omega) ?_ this.1 this.2
  rw [T0,T3,q3,q2]
  rcases qs with h | h <;> rw [h] <;> decide

end EqualRuns.Word.Cut.Path
