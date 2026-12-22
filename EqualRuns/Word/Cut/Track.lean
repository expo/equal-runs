import EqualRuns.Word.Cut.Index
import EqualRuns.Word.Cut.Open
import EqualRuns.Word.Cut.Shape

/-!
Runs of a word on a path, and the `Road` formed by its boundaries.
-/
namespace EqualRuns.Word.Cut.Path
variable {f g p q : Tape} {n r m l h i j x c s z : Int} {F G b : Int → Int} {L : List Int}

/-- Color 1 or -1 on the path, 0 outside. -/
def tone (f : Tape) (n x : Int) : Int := if 0≤x ∧ x<n then sign (f x) else 0
/-- Colors within r of position c, summed. -/
def pull (f : Tape) (n r c : Int) : Int := span (fun k => tone f n (c+k)+tone f n (c-k)) 1 (r+1)
def energy (f : Tape) (n r : Int) : Int :=
  span (fun k => span (fun x => tone f n x*tone f n (x+k)) 0 n) 1 (r+1)

theorem toneIn (lo : 0≤x) (hi : x<n) : tone f n x=sign (f x) := ite_eq_left ⟨lo,hi⟩
theorem toneOut (h : x<0 ∨ n≤x) : tone f n x=0 := ite_eq_right (by omega)

theorem keptEnergy (f : Tape) (rad : 0≤r) (rn : r≤n) :
    2*kept f n r = span (fun k => n-k) 1 (r+1) + energy f n r := by
  unfold kept energy
  rw [←scale,←Word.add]
  refine congr (by omega) fun k _ _ => ?_
  unfold level
  rw [←scale,join (fun x => tone f n x*tone f n (x+k)) (show 0≤n-k by omega) (show n-k≤n by omega),
    vanish (fun x => tone f n x*tone f n (x+k)) (show n-k≤n by omega) fun x l h => by
      rw [toneOut (x := x+k) (Or.inr (by omega)),Int.mul_zero]]
  have : span (fun i => 2*same (f i) (f (i+k))) 0 (n-k) =
      span (fun i => 1+tone f n i*tone f n (i+k)) 0 (n-k) := by
    refine congr (by omega) fun i l h => ?_
    rw [double,toneIn l (by omega),toneIn (by omega) (by omega)]
  rw [this,Word.add,constant _ (by omega)]; omega

/-- Change of the color of one position. -/
theorem energyFlip (lo : 0≤c) (hi : c<n) (rad : 0≤r) (at' : g c=!(f c))
    (rest : ∀ x, x≠c → g x=f x) :
    energy g n r = energy f n r-2*(tone f n c*pull f n r c) := by
  have tg (x : Int) : tone g n x = tone f n x-(if x=c then 2*tone f n c else 0) := by
    by_cases e : x=c
    · subst e; rw [ite_eq_left rfl,toneIn lo hi,toneIn lo hi,at']; cases f x <;> decide
    · rw [ite_eq_right e,Int.sub_zero]; unfold tone; rw [rest x e]
  unfold energy pull
  rw [show 2*(tone f n c*span (fun k => tone f n (c+k)+tone f n (c-k)) 1 (r+1)) =
    2*tone f n c*span (fun k => tone f n (c+k)+tone f n (c-k)) 1 (r+1) by grind,←scale,←Word.sub]
  refine congr (by omega) fun k kl _ => ?_
  have e : span (fun x => tone g n x*tone g n (x+k)) 0 n =
      span (fun x => tone f n x*tone f n (x+k)-((if x=c then 2*tone f n c*tone f n (c+k) else 0)+
        (if x=c-k then 2*tone f n c*tone f n (c-k) else 0))) 0 n := by
    refine congr (by omega) fun x _ _ => ?_
    by_cases a : x=c <;> grind
  rw [e,Word.sub,Word.add,spike _ lo hi]
  by_cases d : 0≤c-k
  · rw [spike _ d (by omega)]; grind
  · rw [vanish (fun x => if x=c-k then 2*tone f n c*tone f n (c-k) else 0) (by omega)
      fun x _ _ => ite_eq_right (by omega),toneOut (x := c-k) (Or.inl (by omega))]
    grind

/-- Runs 0 to m of a word on the path; run i begins at b i and has color s times the parity of i. -/
structure Rows (f : Tape) (n m : Int) (b : Int → Int) (s : Int) : Prop where
  num : 0≤m
  zero : b 0=0
  top : b (m+1)=n
  grow : ∀ i, 0≤i → i≤m → b i<b (i+1)
  unit : s*s=1
  color : ∀ i x, 0≤i → i≤m → b i≤x → x<b (i+1) → sign (f x)=s*alt i

/-- Every word on the path consists of runs: boundary i is the first position
with i color changes up to it. -/
theorem rowsExist (f : Tape) (pos : 0<n) : ∃ m b s, Rows f n m b s := by
  have zero : rank f 0 0=0 := by unfold rank; rw [ite_eq_left (Int.le_refl _),nil]
  have key (i : Int) : ∃ x, (0≤x ∧ (x=n ∨ i≤rank f 0 x)) ∧ ∀ y, (0≤y ∧ (y=n ∨ i≤rank f 0 y)) → x≤y :=
    least ⟨n,by omega,.inl rfl⟩ fun _ h => h.1
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice key
  have at' (i x : Int) (lo : 0≤x) (hi : x<n) : b i≤x ↔ i≤rank f 0 x := by
    refine ⟨fun le => ?_,fun le => (hb i).2 x ⟨lo,.inr le⟩⟩
    rcases (hb i).1.2 with e | e
    · omega
    · exact Int.le_trans e (rankMono f 0 le)
  have cap (i : Int) : 0≤b i ∧ b i≤n := ⟨(hb i).1.1,(hb i).2 n ⟨by omega,.inl rfl⟩⟩
  have last := fun i => at' i (n-1) (by omega) (by omega)
  refine ⟨rank f 0 (n-1),b,sign (f 0),?_,?_,?_,fun i lo hi => ?_,square _,fun i x lo hi l h => ?_⟩
  · have := rankMono f 0 (show 0≤n-1 by omega); omega
  · have := (at' 0 0 (by omega) pos).2 (by omega); have := cap 0; omega
  · have := (last (rank f 0 (n-1)+1)).1; have := cap (rank f 0 (n-1)+1); omega
  · apply Int.lt_of_not_ge; intro le
    have a := (last i).2 hi
    have c := (at' (i+1) (b i) (cap i).1 (by omega)).1 le
    have d := rankStep f 0 (b i)
    have e := (edgeRange f (b i)).2
    by_cases z : b i=0
    · rw [z,zero] at c; omega
    · have := (at' i (b i-1) (by have := cap i; omega) (by omega)).2 (by omega); omega
  · have xn : x<n := by have := cap (i+1); omega
    have x0 : 0≤x := by have := cap i; omega
    have := (at' i x x0 xn).1 l
    have : ¬i+1≤rank f 0 x := fun e => by have := (at' (i+1) x x0 xn).2 e; omega
    rw [signRank f 0 x,show rank f 0 x=i by omega]

namespace Rows
variable (w : Rows f n m b s)
include w

theorem lt (lo : 0≤i) (ij : i<j) (hi : j≤m+1) : b i<b j := by
  have := grows (Int.le_of_lt ij) fun k a c => w.grow k (by omega) (by omega); omega

theorem le (lo : 0≤i) (ij : i≤j) (hi : j≤m+1) : b i≤b j := by
  have := grows ij fun k a c => w.grow k (by omega) (by omega); omega

theorem inside (lo : 1≤i) (hi : i≤m) : 1≤b i ∧ b i<n := by
  have a := w.lt (show (0:Int)≤0 by omega) (show 0<i by omega) (by omega)
  have c := w.lt (show 0≤i by omega) (show i<m+1 by omega) (by omega)
  rw [w.zero] at a; rw [w.top] at c; omega

/-- The number of boundaries up to a given place. -/
theorem upto (T : Int) : ∃ u, 0≤u ∧ u≤m ∧ ∀ i, 1≤i → i≤m → (i≤u ↔ b i≤T) := by
  obtain ⟨u,⟨u0,um,le⟩,top⟩ := maximum (p := fun u => 0≤u ∧ u≤m ∧ (1≤u → b u≤T)) (u := m)
    ⟨0,by have := w.num; omega⟩ fun _ h => h.2.1
  refine ⟨u,u0,um,fun i lo hi => ⟨fun iu => ?_,fun le => top i ⟨by omega,hi,fun _ => le⟩⟩⟩
  have := w.le (show 0≤i by omega) iu (by omega); omega

theorem toneAt (lo : 0≤i) (hi : i≤m) (a : b i≤x) (c : x<b (i+1)) : tone f n x=s*alt i := by
  have p := w.le (show (0:Int)≤0 by omega) lo (by omega)
  have q := w.le (show 0≤i+1 by omega) (show i+1≤m+1 by omega) (by omega)
  rw [w.zero] at p; rw [w.top] at q
  rw [toneIn (by omega) (by omega)]; exact w.color i x lo hi a c

theorem before (lo : 1≤i) (hi : i≤m) : tone f n (b i-1)=-(s*alt i) := by
  have := w.grow (i-1) (by omega) (by omega)
  rw [Int.sub_add_cancel] at this
  rw [w.toneAt (i := i-1) (by omega) (by omega) (by omega) (by rw [Int.sub_add_cancel]; omega)]
  have := altStep (i-1); grind

theorem at' (lo : 1≤i) (hi : i≤m) : tone f n (b i)=s*alt i :=
  w.toneAt (by omega) hi (Int.le_refl _) (w.grow i (by omega) hi)

theorem splits (lo : 1≤i) (hi : i≤m) : splitAt f (b i) := by
  have ⟨p,q⟩ := w.inside lo hi
  have a := w.before lo hi; have c := w.at' lo hi
  rw [toneIn (by omega) (by omega)] at a c
  intro e
  rw [e] at a
  have := square (f (b i))
  have z : sign (f (b i))=0 := by omega
  rw [z] at this; omega

end Rows

/-- The reach functions of the boundaries. -/
structure Reaches (b : Int → Int) (n r m l h : Int) (F G : Int → Int) : Prop where
  f : ∀ i, 0≤F i ∧ F i≤m ∧ ∀ j, 1≤j → j≤m → (j≤F i ↔ b j≤b i+r)
  g : ∀ j, 1≤G j ∧ G j≤m+1 ∧ ∀ i, 1≤i → i≤m → (G j≤i ↔ b j≤b i+r)
  l : 0≤l ∧ l≤m ∧ ∀ i, 1≤i → i≤m → (i≤l ↔ b i≤r)
  h : 0≤h ∧ h≤m ∧ ∀ i, 1≤i → i≤m → (i≤h ↔ b i+r<n)

theorem Rows.reaches (w : Rows f n m b s) (r : Int) : ∃ l h F G, Reaches b n r m l h F G := by
  obtain ⟨F,hF⟩ := Classical.axiomOfChoice fun i => w.upto (b i+r)
  obtain ⟨G,hG⟩ := Classical.axiomOfChoice fun j => w.upto (b j-r-1)
  obtain ⟨l,hl⟩ := w.upto r
  obtain ⟨h,hh⟩ := w.upto (n-r-1)
  refine ⟨l,h,F,fun j => G j+1,⟨hF,?_,hl,⟨hh.1,hh.2.1,fun i a c => by have := hh.2.2 i a c; omega⟩⟩⟩
  intro j
  obtain ⟨a,c,d⟩ := hG j
  exact ⟨by omega,by omega,fun i p q => by have := d i p q; omega⟩

/-- The boundaries with indices in L, as a set of positions. -/
def among (b : Int → Int) (L : List Int) (x : Int) : Bool := L.any fun i => decide (x=b i)

theorem amongYes (h : among b L x=true) : ∃ i, i∈L ∧ x=b i := by
  obtain ⟨i,a,c⟩ := List.any_eq_true.1 h
  exact ⟨i,a,of_decide_eq_true c⟩

theorem amongNo (no : ∀ i, i∈L → x≠b i) : among b L x=false :=
  Bool.eq_false_iff.2 fun h => by obtain ⟨i,a,e⟩ := amongYes h; exact no i a e

theorem amongCons (no : among b L (b c)=false) (x : Int) :
    among b (c::L) x=xor (among b L x) (decide (x=b c)) := by
  show (decide (x=b c) || among b L x)=_
  by_cases e : x=b c
  · subst e; rw [no]; simp
  · rw [decide_eq_false e]; simp

theorem toneXor (f p : Tape) (n x : Int) :
    tone (fun x => xor (f x) (p x)) n x=tone f n x-2*(bit (p x)*tone f n x) := by
  unfold tone; split
  · dsimp only; cases f x <;> cases p x <;> decide
  · simp

/-- The chosen boundaries before the boundary c and within r of it. -/
theorem amongTies (w : Rows f n m b s) (z : Reaches b n r m l h F G) (rad : 0≤r) (c1 : 1≤c) (cm : c≤m) :
    ∀ L : List Int, Desc m L → (∀ i, i∈L → i<c) →
      s*alt c*span (fun k => bit (among b L (b c-k))*tone f n (b c-k)) 1 (r+1)=ties F c L
  | [], _, _ => by rw [vanish _ (by omega) fun _ _ _ => by simp [among,bit]]; exact Int.mul_zero _
  | i::L, desc, below => by
    have ⟨⟨i1,im⟩,small,d⟩ := descCons.1 desc
    have ic := below i (List.mem_cons_self ..)
    have lt := w.lt (show 0≤i by omega) ic (by omega)
    have no : among b L (b i)=false := amongNo fun j hj e => by
      have := (d.2 j hj).1; have := w.lt (show 0≤j by omega) (small j hj) (by omega); omega
    have part (x : Int) : bit (among b (i::L) x)*tone f n x=
        (if x=b i then tone f n (b i) else 0)+bit (among b L x)*tone f n x := by
      rw [amongCons no]
      by_cases e : x=b i
      · subst e; rw [no]; simp [bit]
      · simp [e]
    have reach := (z.f i).2.2 c c1 cm
    have one : s*alt c*(s*alt i)=alt (c-i) := by rw [←altSub]; have := w.unit; grind
    rw [congr (by omega) fun k _ _ => part (b c-k),Word.add,Int.mul_add,
      amongTies w z rad c1 cm L d fun j hj => below j (List.mem_cons_of_mem _ hj),tiesCons]
    by_cases near : c≤F i
    · rw [ite_eq_left (show i<c ∧ c≤F i from ⟨ic,near⟩),oneTerm _ (show 1≤b c-b i by omega) (show b c-b i<r+1 by omega) fun k _ _ ne =>
        ite_eq_right (by omega),ite_eq_left (by omega),w.at' i1 im,one]
    · rw [ite_eq_right (show ¬(i<c ∧ c≤F i) by omega),vanish _ (by omega) fun k _ _ => ite_eq_right (by omega),Int.mul_zero]

/-- The two ends of the windows of a boundary, by the parity of the numbers of boundaries in them. -/
theorem Rows.sides (w : Rows f n m b s) (z : Reaches b n r m l h F G) (rad : 0<r) (c1 : 1≤c) (cm : c≤m) :
    s*alt c*tone f n (b c+r)=1-rgt F h c ∧ s*alt c*tone f n (b c-1-r)=lft G l c-1 := by
  have ss := w.unit
  have sign (j : Int) : s*alt c*(s*alt j)=alt (c-j) := by rw [←altSub]; grind
  constructor
  · have fz := z.f c
    have hz := z.h.2.2 c c1 cm
    unfold rgt
    by_cases y : h<c
    · rw [ite_eq_left y,toneOut (Or.inr (by omega))]; omega
    · have cf := (fz.2.2 c c1 cm).2 (by omega)
      have lo := (fz.2.2 (F c) (by omega) fz.2.1).1 (Int.le_refl _)
      have hi : b c+r<b (F c+1) := by
        by_cases q : F c=m
        · rw [q,w.top]; omega
        · have := fz.2.2 (F c+1) (by omega) (by omega); omega
      rw [ite_eq_right y,w.toneAt (by omega) fz.2.1 lo hi,sign]
      unfold alt; omega
  · have gz := z.g c
    have lz := z.l.2.2 c c1 cm
    unfold lft
    by_cases y : c≤l
    · rw [ite_eq_left y,toneOut (Or.inl (by omega))]; omega
    · have cg := (gz.2.2 c c1 cm).2 (by omega)
      have hi := (gz.2.2 (G c) gz.1 (by omega)).1 (Int.le_refl _)
      have lo : b (G c-1)≤b c-1-r := by
        by_cases q : G c=1
        · rw [q,show (1:Int)-1=0 by omega,w.zero]; omega
        · have := gz.2.2 (G c-1) (by omega) (by omega); omega
      rw [ite_eq_right y,w.toneAt (i := G c-1) (by omega) (by omega) lo (by rw [Int.sub_add_cancel]; omega),sign]
      unfold alt; omega

/-- Moving the boundaries in L both ways changes the energy by twice the toll. -/
theorem both (w : Rows f n m b s) (z : Reaches b n r m l h F G) (rad : 0<r) :
    ∀ L : List Int, Desc m L →
      energy (right f (among b L)) n r+energy (left f (among b L)) n r=2*energy f n r+2*toll F G l h L
  | [], _ => by
    have e : right f (among b [])=f ∧ left f (among b [])=f := by
      constructor <;> funext x <;> simp [right,left,among]
    rw [e.1,e.2]; show _=_+2*(0:Int); omega
  | c::L, desc => by
    have ⟨⟨c1,cm⟩,small,d⟩ := descCons.1 desc
    have rest := both w z rad L d
    have ins := w.inside c1 cm
    have none (x : Int) (le : b c≤x) : among b L x=false := amongNo fun i hi e => by
      have := (d.2 i hi).1; have := w.lt (show 0≤i by omega) (small i hi) (by omega); omega
    have off (x : Int) (le : b c≤x) : bit (among b L x)=0 := by rw [none x le]; rfl
    have cons := amongCons (none _ (Int.le_refl _))
    have r1 := energyFlip (f := right f (among b L)) (g := right f (among b (c::L))) (c := b c) (n := n) (r := r)
      (by omega) ins.2 (by omega) (by unfold right; rw [cons]; simp) (fun x ne => by unfold right; rw [cons]; simp [ne])
    have r2 := energyFlip (f := left f (among b L)) (g := left f (among b (c::L))) (c := b c-1) (n := n) (r := r)
      (by omega) (by omega) (by omega) (by unfold left; rw [cons,Int.sub_add_cancel]; simp) (fun x ne => by
        unfold left; rw [cons]; simp [show x+1≠b c by omega])
    have tr (x : Int) : tone (right f (among b L)) n x=tone f n x-2*(bit (among b L x)*tone f n x) := toneXor ..
    have tl (x : Int) : tone (left f (among b L)) n x=tone f n x-2*(bit (among b L (x+1))*tone f n x) :=
      toneXor f (fun x => among b L (x+1)) n x
    have flip (x : Int) : bit (among b L x)*tone f n (x-1)= -(bit (among b L x)*tone f n x) := by
      by_cases e : among b L x=true
      · obtain ⟨i,hi,rfl⟩ := amongYes e
        have q := d.2 i hi
        rw [w.before q.1 q.2,w.at' q.1 q.2,Int.mul_neg]
      · rw [show among b L x=false by simpa using e]; simp [bit]
    -- the windows of the moved boundary
    have a := telescope (fun k => tone f n (b c+k-1)) (show 1≤r+1 by omega)
    have e := telescope (fun k => -tone f n (b c-k)) (show 1≤r+1 by omega)
    rw [show b c+(r+1)-1=b c+r by omega,Int.add_sub_cancel] at a
    rw [show b c-(r+1)=b c-1-r by omega] at e
    have win : pull (right f (among b L)) n r (b c)-pull (left f (among b L)) n r (b c-1)=
        tone f n (b c+r)-tone f n (b c)+(-tone f n (b c-1-r)- -tone f n (b c-1))-
          4*span (fun k => bit (among b L (b c-k))*tone f n (b c-k)) 1 (r+1) := by
      rw [←a,←e,←Word.add,←scale,←Word.sub]
      unfold pull
      rw [←Word.sub]
      refine congr (by omega) fun k k1 _ => ?_
      have := flip (b c-k)
      rw [tr,tr,tl,tl,show b c-1+k+1=b c+k by omega,show b c-1-k+1=b c-k by omega,off (b c+k) (by omega),
        show b c+(k+1)-1=b c+k by omega,show b c-(k+1)=b c-1-k by omega,show b c-1+k=b c+k-1 by omega]
      rw [show b c-k-1=b c-1-k by omega] at this
      omega
    have tie := amongTies w z (by omega) c1 cm L d small
    have ⟨s1,s2⟩ := w.sides z rad c1 cm
    have t1 := tr (b c); have t2 := tl (b c-1)
    rw [Int.sub_add_cancel] at t2
    rw [off _ (Int.le_refl _)] at t1 t2
    rw [t1,w.at' c1 cm] at r1; rw [t2,w.before c1 cm] at r2; rw [w.at' c1 cm,w.before c1 cm] at win
    have one : s*alt c*(s*alt c)=1 := by have := w.unit; have := altSquare c; grind
    rw [tollCons small,r1,r2]
    clear tr tl flip a e off none cons
    grind

theorem roadOf {top : Nat} (large : n≤top) (best : Best n r top f) (w : Rows f n m b s)
    (z : Reaches b n r m l h F G) (rad : 0<r) (rn : r≤n) : Road m l h F G where
  fwd := by
    intro i a c; have k := z.f i; exact ⟨(k.2.2 i a c).2 (by omega),k.2.1⟩
  bwd := by
    intro j a c; have k := z.g j; exact ⟨k.1,(k.2.2 j a c).2 (by omega)⟩
  link := by
    intro i j a c d e
    rw [(z.f i).2.2 j d e,(z.g j).2.2 i a c]
  low := ⟨z.l.1,z.l.2.1⟩
  high := ⟨z.h.1,z.h.2.1⟩
  left := by
    intro one
    have lm := z.l.2.1
    refine ((z.f 1).2.2 l one lm).2 ?_
    have := (z.l.2.2 l one lm).1 (Int.le_refl _)
    have := w.inside (show (1:Int)≤1 by omega) (by omega)
    omega
  right := by
    intro i a c d
    have k := z.f i
    have o := z.h.2.2 i a d
    have e := w.inside (show 1≤m by omega) (Int.le_refl m)
    exact Int.le_antisymm k.2.1 ((k.2.2 m (by omega) (Int.le_refl _)).2 (by omega))
  cost := by
    intro L d ne
    have inn : Inner f (among b L) n := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := amongYes hx
      have q := d.2 i hi
      have e := w.inside q.1 q.2
      exact ⟨e.1,e.2,w.splits q.1 q.2⟩
    have some : ∃ x, among b L x=true := by
      cases L with
      | nil => exact (ne rfl).elim
      | cons c L => exact ⟨b c,by simp [among]⟩
    have st := stuckPath large best inn some
    have k0 := keptEnergy f (show 0≤r by omega) rn
    have k1 := keptEnergy (right f (among b L)) (show 0≤r by omega) rn
    have k2 := keptEnergy (left f (among b L)) (show 0≤r by omega) rn
    have k3 := both w z rad L d
    omega

end EqualRuns.Word.Cut.Path
