import EqualRuns.Word.Cut.Track
import EqualRuns.Word.Cut.Value

/-!
The number of cut edges of a word on a path, as a sum over pairs of
consecutive runs, and words with given run lengths.
-/
namespace EqualRuns.Word.Cut.Path
variable {f : Tape} {n r m d e s : Int} {b : Int → Int}

/-- Cut pairs that end at position y. -/
def opp (f : Tape) (r y : Int) : Int := span (fun j => if 0≤j then 1-same (f y) (f j) else 0) (y-r) y

theorem cutSites (f : Tape) (np : 0≤n) (rad : 0≤r) : cut f n r=span (opp f r) 0 n := by
  have e (y : Int) : opp f r y=span (fun k => if k≤y then 1-same (f y) (f (y-k)) else 0) 1 (r+1) := by
    have := reverse (fun j => if 0≤j then 1-same (f y) (f j) else 0) (show 1≤r+1 by omega) y
    rw [show y-(r+1)+1=y-r by omega,Int.sub_add_cancel] at this
    exact this.symm.trans (congr (by omega) fun k _ _ => by simp only [Int.sub_nonneg])
  rw [congr np fun y _ _ => e y,exchange (fun y k => if k≤y then 1-same (f y) (f (y-k)) else 0) 0 n 1 (r+1) (by omega)]
  refine congr (by omega) fun k lo hi => ?_
  by_cases kn : k≤n
  · have s := shift (fun y => if k≤y then 1-same (f y) (f (y-k)) else 0) 0 (n-k) k
    rw [Int.zero_add,Int.sub_add_cancel] at s
    rw [join _ (show 0≤k by omega) kn,vanish _ (show 0≤k by omega) fun y _ h => ite_eq_right (by omega),
      Int.zero_add,←s]
    refine congr (by omega) fun i l h => ?_
    rw [ite_eq_left (by omega),Int.add_sub_cancel,Word.symm]
  · rw [vanish _ np fun y _ h => ite_eq_right (by omega)]
    unfold span; rw [show (n-k-0).toNat=0 by omega]; rfl

/-- Twice the cut is at least the sum of pay over the consecutive runs. The two
are equal if any two consecutive inner runs sum to at least r. -/
theorem Rows.worth (w : Rows f n m b s) (rad : 0≤r) :
    span (fun i => pay r (b i-b (i-1)) (b (i+1)-b i)) 1 (m+1)≤2*cut f n r ∧
    ((∀ i, 1≤i → i+2≤m → b i+r≤b (i+2)) →
      2*cut f n r=span (fun i => pay r (b i-b (i-1)) (b (i+1)-b i)) 1 (m+1)) := by
  have num := w.num
  have low {i : Int} (lo : 0≤i) (hi : i≤m+1) : 0≤b i := by
    have := w.le (Int.le_refl 0) lo hi; rwa [w.zero] at this
  have alike {i j x y : Int} (hi : 0≤i ∧ i≤m) (hj : 0≤j ∧ j≤m) (y1 : b i≤y ∧ y<b (i+1)) (x1 : b j≤x ∧ x<b (j+1)) :=
    sameAt (w.color i y hi.1 hi.2 y1.1 y1.2) (w.color j x hj.1 hj.2 x1.1 x1.2)
  have total : 2*cut f n r=span (fun i => 2*span (opp f r) (b i) (b (i+1))) 1 (m+1) := by
    have p := pieces (opp f r) (show 0≤m+1 by omega) fun i a c => w.grow i a (by omega)
    have g := w.grow 0 (by omega) num
    rw [first _ (show 0<m+1 by omega),vanish (opp f r) (Int.le_of_lt g) fun y l h => vanish _ (by omega) fun j _ c => by
      by_cases j0 : 0≤j
      · have := alike ⟨Int.le_refl 0,num⟩ ⟨Int.le_refl 0,num⟩ ⟨l,h⟩ ⟨by rw [w.zero]; exact j0,by omega⟩
        unfold alt at this; omega
      · exact ite_eq_right j0,w.zero,w.top,Int.zero_add,Int.zero_add] at p
    rw [cutSites f (by have := low (show 0≤m+1 by omega) (Int.le_refl _); rwa [w.top] at this) rad,p,scale]
  have run (i : Int) (lo : 1≤i) (hi : i<m+1) := by
    have g := w.grow (i-1) (by omega) (by omega); rw [Int.sub_add_cancel] at g
    have c := low (show 0≤i-1 by omega) (by omega)
    have back {j y : Int} (a : b i≤y) (d : y<b (i+1)) (q : b (i-1)≤j ∧ j<b i) :=
      alike (i := i) (j := i-1) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨a,d⟩ (by rwa [Int.sub_add_cancel])
    exact across (r := r) (g := fun y j => if 0≤j then 1-same (f y) (f j) else 0) (O := b (i-1)) (P := b i)
      (Q := b (i+1)) (fun y j => by have := range (f y) (f j); split <;> omega) rad (Int.le_of_lt g)
      (Int.le_of_lt (w.grow i (by omega) (by omega)))
      (fun y j a d p q => by have := back a d ⟨p,q⟩; unfold alt at this; omega)
      (fun y j a d p q => by
        have := alike (i := i) (j := i) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨a,d⟩ ⟨p,by omega⟩
        unfold alt at this; omega)
  rw [total]
  refine ⟨mono (by omega) fun i lo hi => (run i lo hi).1,fun far => congr (by omega) fun i lo hi =>
    (run i lo hi).2 fun y j a c p q => ?_⟩
  by_cases j0 : 0≤j
  · have z := w.zero
    have i2 : 2≤i := by
      apply Int.le_of_not_gt; intro lt; rw [show i-1=0 by omega] at q; omega
    have : b (i-2)≤j := by
      by_cases i3 : i=2
      · rw [i3,show (2:Int)-2=0 by rfl,z]; exact j0
      · have := far (i-2) (by omega) (by omega); rw [Int.sub_add_cancel] at this; omega
    have := alike (i := i) (j := i-2) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨a,c⟩
      ⟨this,by rwa [show i-2+1=i-1 by omega]⟩
    unfold alt at this; omega
  · exact ite_eq_right j0

/-- A word with given places of its boundaries: count those up to a position. -/
theorem wordOf (num : 0≤m) (zero : b 0=0) (top : b (m+1)=n) (grow : ∀ i, 0≤i → i≤m → b i<b (i+1)) :
    ∃ f, Rows f n m b 1 := by
  refine ⟨fun x => decide (span (fun j => if b j≤x then (1:Int) else 0) 1 (m+1)%2=0),num,zero,top,grow,rfl,
    fun i x lo hi l h => ?_⟩
  have up {j k : Int} (a : 0≤j) (jk : j≤k) (c : k≤m+1) := grows jk fun i d e => grow i (by omega) (by omega)
  rw [join _ (show 1≤i+1 by omega) (show i+1≤m+1 by omega),
    ones _ (show 1≤i+1 by omega) fun j a c => ite_eq_left (by have := up (show 0≤j by omega) (show j≤i by omega) (by omega); omega),
    vanish _ (show i+1≤m+1 by omega) fun j a c => ite_eq_right (by have := up (show 0≤i+1 by omega) a (by omega); omega),
    show i+1-1+0=i by omega,signEven,Int.one_mul]

/-- A word with run lengths e, c 1, …, c (m-1), d has at least this many cut edges. -/
theorem build (c : Int → Int) (mp : 1≤m) (e1 : 1≤e) (d1 : 1≤d) (c1 : ∀ i, 1≤i → i<m → 1≤c i)
    (sum : e+span c 1 m+d=n) (rad : 0≤r) :
    ∃ f, m*gap r 0-gap r e-gap r d-2*span (fun i => gap r (c i)) 1 m+
      (if 2≤m then gap r (e+c 1) else 0)≤2*cut f n r := by
  let t i := if i=0 then e else if i=m then d else c i
  have t0 : t 0=e := ite_eq_left rfl
  have tm : t m=d := (ite_eq_right (by omega)).trans (ite_eq_left rfl)
  have tc (i : Int) (lo : 1≤i) (hi : i<m) : t i=c i := (ite_eq_right (by omega)).trans (ite_eq_right (by omega))
  have step (i : Int) (lo : 0≤i) : span t 0 (i+1)-span t 0 i=t i := by rw [last t lo]; omega
  obtain ⟨f,w⟩ := wordOf (n := n) (b := span t 0) (m := m) (by omega) (nil ..)
    (by rw [last t (show 0≤m by omega),first t (show 0<m by omega),t0,tm,Int.zero_add,congr mp tc]; exact sum) fun i lo hi => by
      have := step i lo
      by_cases z : i=0
      · rw [z,t0] at this; rw [z]; omega
      by_cases q : i=m
      · rw [q,tm] at this; rw [q]; omega
      · have := tc i (by omega) (by omega); have := c1 i (by omega) (by omega); omega
  refine ⟨f,Int.le_trans ?_ (w.worth rad).1⟩
  have p := payAll t r mp
  have k := congr (show 1≤m+1 by omega) (f := fun i => pay r (t (i-1)) (t i))
    (g := fun i => pay r (span t 0 i-span t 0 (i-1)) (span t 0 (i+1)-span t 0 i)) fun i lo _ => by
      have := step (i-1) (by omega); rw [Int.sub_add_cancel] at this; rw [this,step i (by omega)]
  rw [k,t0,tm,congr mp fun i lo hi => by rw [tc i lo hi],first (fun i => gap r (t (i-1)+t i)) (show 1<m+1 by omega),Int.sub_self,t0] at p
  have rest := nonneg (a := 1+1) (b := m+1) fun i _ _ => gapNonneg r (t (i-1)+t i)
  have q := gapNonneg r (e+t 1)
  split
  · rw [tc 1 (Int.le_refl _) (by omega)] at p q; omega
  · omega

end EqualRuns.Word.Cut.Path
