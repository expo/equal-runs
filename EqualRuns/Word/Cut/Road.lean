import EqualRuns.Word.Cut.Grid

/-!
Boundaries of a word on a path, by index 1 to m. The boundaries up to l lie
within r of the left end, and those after h within r of the right end.
`Road` says that no nonempty set of boundaries can move at no cost.
-/
namespace EqualRuns.Word.Cut.Path
variable {m l h i j a b c d x y z g k e : Int} {F G : Int → Int} {L : List Int}

/-- Right cost of a boundary: 1 near the right end, else 2 or 0 by parity. -/
def rgt (F : Int → Int) (h i : Int) : Int := if h<i then 1 else 2*((F i-i)%2)
def lft (G : Int → Int) (l i : Int) : Int := if i≤l then 1 else 2*((i-G i)%2)

/-- The members of L within the radius before c, counted with signs. -/
def ties (F : Int → Int) (c : Int) (L : List Int) : Int :=
  (L.map fun i => if i<c ∧ c≤F i then alt (c-i) else 0).sum

/-- The cost of moving the boundaries in L. -/
def toll (F G : Int → Int) (l h : Int) (L : List Int) : Int :=
  (L.map fun c => lft G l c+rgt F h c+4*ties F c L).sum

/-- Boundaries listed from the last to the first. -/
def Desc (m : Int) (L : List Int) : Prop := L.Pairwise (·>·) ∧ ∀ i, i∈L → 1≤i ∧ i≤m

structure Road (m l h : Int) (F G : Int → Int) : Prop where
  fwd : ∀ i, 1≤i → i≤m → i≤F i ∧ F i≤m
  bwd : ∀ j, 1≤j → j≤m → 1≤G j ∧ G j≤j
  link : ∀ i j, 1≤i → i≤m → 1≤j → j≤m → (j≤F i ↔ G j≤i)
  low : 0≤l ∧ l≤m
  high : 0≤h ∧ h≤m
  left : 1≤l → l≤F 1
  right : ∀ i, 1≤i → h<i → i≤m → F i=m
  cost : ∀ L, Desc m L → L≠[] → 0<toll F G l h L

theorem descCons : Desc m (c::L) ↔ (1≤c ∧ c≤m) ∧ (∀ i, i∈L → i<c) ∧ Desc m L := by
  simp only [Desc,List.pairwise_cons,List.forall_mem_cons]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨c,a,b,d⟩,fun ⟨c,a,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

theorem tiesCons : ties F c (i::L)=(if i<c ∧ c≤F i then alt (c-i) else 0)+ties F c L := rfl

theorem tiesNone (no : ∀ i, i∈L → ¬(i<c ∧ c≤F i)) : ties F c L=0 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have ⟨a,b⟩ := List.forall_mem_cons.1 no
    rw [tiesCons,ite_eq_right a,ih b]; rfl

/-- Add a boundary after all the others. -/
theorem tollCons (top : ∀ i, i∈L → i<c) :
    toll F G l h (c::L)=lft G l c+rgt F h c+4*ties F c L+toll F G l h L := by
  unfold toll
  rw [List.map_cons,List.sum_cons,tiesCons,ite_eq_right (by omega),Int.zero_add]
  congr 2
  exact List.map_congr_left fun i hi => by
    rw [tiesCons,ite_eq_right (by have := top i hi; omega),Int.zero_add]

theorem lftLe (G : Int → Int) (l i : Int) : 0≤lft G l i ∧ lft G l i≤2 := by
  unfold lft; split <;> omega
theorem rgtLe (F : Int → Int) (h i : Int) : 0≤rgt F h i ∧ rgt F h i≤2 := by
  unfold rgt; split <;> omega

/-- A full right mark: untruncated with an even number of boundaries ahead. -/
def Ahead (F : Int → Int) (h i : Int) := i≤h ∧ (F i-i)%2=0
def Behind (G : Int → Int) (l j : Int) := l<j ∧ (j-G j)%2=0

theorem Ahead.free (a : Ahead F h i) : rgt F h i=0 := by
  unfold rgt; rw [ite_eq_right (by have := a.1; omega),a.2]; rfl
theorem Behind.free (a : Behind G l j) : lft G l j=0 := by
  unfold lft; rw [ite_eq_right (by have := a.1; omega),a.2]; rfl
theorem lftNear (le : i≤l) : lft G l i=1 := ite_eq_left le
theorem rgtNear (lt : h<i) : rgt F h i=1 := ite_eq_left lt

namespace Road

/-- Four boundaries cannot move at no cost. -/
theorem costFour (r : Road m l h F G) (one : 1≤a) (ab : a<b) (bc : b<c) (cd : c<d) (top : d≤m) :
    0<lft G l a+rgt F h a+(lft G l b+rgt F h b)+(lft G l c+rgt F h c)+(lft G l d+rgt F h d)+
      4*((if b≤F a then alt (b-a) else 0)+(if c≤F a then alt (c-a) else 0)+(if d≤F a then alt (d-a) else 0)+
        (if c≤F b then alt (c-b) else 0)+(if d≤F b then alt (d-b) else 0)+(if d≤F c then alt (d-c) else 0)) := by
  have := r.cost [d,c,b,a] ⟨by simp; omega,by simp; omega⟩ (by simp)
  rw [tollCons (by simp; omega),tollCons (by simp; omega),tollCons (by simp; omega),tollCons (by simp)] at this
  simp only [tiesCons,ab,bc,cd,show a<c by omega,show a<d by omega,show b<d by omega,true_and] at this
  simp only [toll,ties,List.map_nil,List.sum_nil] at this
  omega

theorem mono (r : Road m l h F G) (one : 1≤i) (le : i≤j) (top : j≤m) : F i≤F j := by
  have := r.fwd i one (by omega)
  exact (r.link j (F i) (by omega) top (by omega) this.2).2
    (Int.le_trans ((r.link i (F i) one (by omega) (by omega) this.2).1 (Int.le_refl _)) le)

theorem within (r : Road m l h F G) (one : 1≤i) (hi : i≤l) (hj : j≤l) : j≤F i := by
  have a := r.left (by omega)
  have b := r.mono (show (1:Int)≤1 by omega) one (by have := r.low; omega)
  omega

/-- A chain with first members up to z and last member b; k counts its half
marks, except the right mark of b. -/
structure Chain (m l h : Int) (F G : Int → Int) (L : List Int) (z b k : Int) : Prop where
  desc : Desc m L
  head : ∃ L', L=b::L' ∧ ∀ i, i∈L' → i≤z
  low : 0≤z ∧ z<b
  cost : toll F G l h L ≤ 2-k+rgt F h b

theorem one (_r : Road m l h F G) (lo : 1≤b) (hi : b≤m) (le : k≤2-lft G l b) :
    Chain m l h F G [b] 0 b k where
  desc := by simp [Desc]; omega
  head := ⟨[],rfl,fun _ no => by cases no⟩
  low := by omega
  cost := by simp [toll,ties]; omega

theorem Chain.add (ch : Chain m l h F G L z b k) (r : Road m l h F G) (lt : b<c) (top : c≤m)
    (hit : c≤F b) (other : (c-b)%2=1) (skip : z=0 ∨ F z<c)
    (le : e≤k+(2-rgt F h b)+(2-lft G l c)) : Chain m l h F G (c::L) b c e := by
  obtain ⟨L',rfl,small⟩ := ch.head
  have lo := ch.low
  have db := ch.desc
  have before (i : Int) (hi : i∈b::L') : i≤b := by
    rcases List.mem_cons.1 hi with rfl | hi
    · exact Int.le_refl _
    · have := small i hi; omega
  have after (i : Int) (hi : i∈b::L') : i<c := by have := before i hi; omega
  refine ⟨descCons.2 ⟨by omega,after,db⟩,⟨_,rfl,before⟩,by omega,?_⟩
  have zero : ties F c L'=0 := tiesNone fun i hi ⟨_,far⟩ => by
    have := db.2 i (List.mem_cons_of_mem _ hi); have low := small i hi
    have := r.mono this.1 low (by omega); omega
  have := ch.cost
  rw [tollCons after,tiesCons,zero,ite_eq_left ⟨lt,hit⟩]
  unfold alt
  omega

theorem Chain.shut (ch : Chain m l h F G L z b k) (r : Road m l h F G)
    (full : 2+rgt F h b≤k) : False := by
  have := r.cost L ch.desc (by obtain ⟨_,rfl,_⟩ := ch.head; exact List.cons_ne_nil _ _)
  have := ch.cost
  omega

theorem apart (r : Road m l h F G) (one' : 1≤i) (top : i≤m) (a : Ahead F h i)
    (b : Behind G l i) : False :=
  (r.one one' top (k := 2) (by rw [b.free]; omega)).shut r (by rw [a.free]; omega)

/-- Extend a chain with one full mark by farthest steps until it ends at a full right mark. -/
theorem walk (r : Road m l h F G) (ai : Ahead F h i) (top : i≤m) (oi : (i-G i)%2=1)
    (n : Nat) : ∀ b z L, (i-b).toNat≤n → Chain m l h F G L z b 2 → (z=0 ∨ F z≤b) → b≤i →
      ¬(i≤F b ∧ (i-b)%2=0) → False := by
  induction n with
  | zero =>
    intro b z L small ch _ le no
    have := ch.low
    have := r.fwd b (by omega) (by omega)
    exact no ⟨by omega,by omega⟩
  | succ n ih =>
    intro b z L small ch skip le no
    have lo := ch.low
    have fb := r.fwd b (by omega) (by omega)
    by_cases eq : b=i
    · exact no ⟨by omega,by omega⟩
    have bh : b≤h := by have := ai.1; omega
    by_cases mb : (F b-b)%2=0
    · exact ch.shut r (by rw [Ahead.free ⟨bh,mb⟩]; omega)
    have rb := rgtLe F h b
    by_cases near : i≤F b
    · have li := lftLe G l i
      exact (ch.add r (c := i) (e := 2) (by omega) top near (by omega) (by omega) (by omega)).shut r
        (by rw [ai.free]; omega)
    by_cases last : i≤F (F b) ∧ (i-F b)%2=0
    · have lx := lftLe G l (b+1)
      have kx := ch.add r (c := b+1) (e := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      have grow := r.mono (show 1≤b by omega) (show b≤b+1 by omega) (by omega)
      by_cases stay : F (b+1)=F b
      · exact kx.shut r (by rw [Ahead.free ⟨by have := ai.1; omega,by omega⟩]; omega)
      have rx := rgtLe F h (b+1)
      have ly := lftLe G l (F b+1)
      have ky := kx.add r (c := F b+1) (e := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      have hit := r.mono (show 1≤F b by omega) (show F b≤F b+1 by omega) (by omega)
      have g1 := r.link b i (by omega) (by omega) (by omega) top
      have g2 := r.link (b+1) i (by omega) (by omega) (by omega) top
      have ry := rgtLe F h (F b+1)
      have li := lftLe G l i
      exact (ky.add r (c := i) (e := 2) (by omega) top (by omega) (by omega) (by omega)
        (by omega)).shut r (by rw [ai.free]; omega)
    · have lf := lftLe G l (F b)
      exact ih (F b) b _ (by omega)
        (ch.add r (by omega) (by omega) (Int.le_refl _) (by omega) (by omega) (by omega))
        (by omega) (by omega) last

/-- Every full right mark precedes every full left mark. -/
theorem order (r : Road m l h F G) (oj : 1≤j) (bj : Behind G l j) (ai : Ahead F h i) (top : i≤m)
    (tj : j≤m) : i<j := by
  apply Int.lt_of_not_ge; intro le
  have ni : (i-G i)%2=1 := by
    by_cases z : (i-G i)%2=0
    · exact (r.apart (by omega) top ai ⟨by have := bj.1; omega,z⟩).elim
    · omega
  by_cases no : ¬(i≤F j ∧ (i-j)%2=0)
  · exact r.walk ai top ni (i-j).toNat j 0 _ (Nat.le_refl _)
      (r.one oj tj (by rw [bj.free]; omega)) (Or.inl rfl) le no
  have ⟨hit,even⟩ := Classical.not_not.1 no
  have oj' : (F j-j)%2=1 := by
    by_cases z : (F j-j)%2=0
    · exact (r.apart oj tj ⟨by have := ai.1; omega,z⟩ bj).elim
    · omega
  have ne : j≠i := by intro e; subst e; exact r.apart oj tj ai bj
  have gi := (r.link j i oj tj (by omega) top).1 hit
  have bi := r.bwd i (by omega) top
  -- the boundary before j reaches i
  have a1 : i≤F (j-1) := (r.link (j-1) i (by omega) (by omega) (by omega) top).2 (by omega)
  have oa : (F (j-1)-(j-1))%2=1 := by
    by_cases z : (F (j-1)-(j-1))%2=0
    · have ra : Ahead F h (j-1) := ⟨by have := ai.1; omega,z⟩
      have la := lftLe G l (j-1)
      have rj := rgtLe F h j
      have one := r.one (b := j-1) (k := 0) (by omega) (by omega) (by omega)
      exact ((one.add r (c := j) (e := 4) (by omega) tj (by omega) (by omega) (Or.inl rfl)
        (by rw [ra.free,bj.free]; omega)).shut r (by omega)).elim
    · omega
  have up := r.mono (show 1≤j-1 by omega) (show j-1≤j by omega) tj
  have fj := r.fwd j oj tj
  have ij := r.mono oj le top
  have all := r.costFour (show 1≤j-1 by omega) (show j-1<j by omega) (show j<i by omega)
    (show i<F (j-1)+1 by omega) (by omega)
  rw [ite_eq_left (show F (j-1)+1≤F i by omega),ite_eq_left (show F (j-1)+1≤F j by omega),
    ite_eq_left (show j≤F (j-1) by omega),ai.free,bj.free] at all
  have q1 := lftLe G l (F (j-1)+1); have q2 := rgtLe F h (F (j-1)+1)
  have q3 := lftLe G l (j-1); have q4 := rgtLe F h (j-1)
  have q5 : lft G l i≤2 := (lftLe G l i).2
  have q6 : rgt F h j≤2 := (rgtLe F h j).2
  unfold alt at all
  omega

end Road
end EqualRuns.Word.Cut.Path
