import EqualRuns.Word.Cut.Road

/-!
The boundaries of a best word on a path: each reaches exactly the next one,
with at most one exception, which reaches none or two.
-/
namespace EqualRuns.Word.Cut.Path
variable {m l h i j a b c d x y z g k e s : Int} {F G : Int → Int} {L : List Int}

namespace Road

theorem oddBack (r : Road m l h F G) (ai : Ahead F h i) (lt : l<i) (top : i≤m) :
    (i-G i)%2=1 := by
  by_cases z : (i-G i)%2=0
  · exact (r.apart (by have := r.low; omega) top ai ⟨lt,z⟩).elim
  · omega

/-- Two boundaries near the left end as the start of a chain. -/
theorem two (r : Road m l h F G) (lo : 2≤s) (hi : s≤l) :
    Chain m l h F G [s,s-1] (s-1) s (2+(2-rgt F h (s-1))) := by
  have lm := r.low
  exact (r.one (b := s-1) (k := 1) (by omega) (by omega) (by rw [lftNear (by omega)]; decide)).add r
    (by omega) (by omega) (r.within (by omega) (by omega) hi) (by omega) (Or.inl rfl)
    (by rw [lftNear hi]; omega)

theorem beyond (r : Road m l h F G) (big : 2≤l) (oi : 1≤i) (ai : Ahead F h i) (_top : i≤m) : l<i := by
  apply Int.lt_of_not_ge; intro le
  by_cases one : i=l
  · have ch := r.two (s := i) (by omega) le
    have := rgtLe F h (i-1)
    exact ch.shut r (by rw [ai.free]; omega)
  · have ch := r.two (s := i+1) (by omega) (by omega)
    rw [show i+1-1=i by omega,ai.free] at ch
    have := rgtLe F h (i+1)
    exact ch.shut r (by omega)

/-- A full right mark does not reach back to the left end. -/
theorem past (r : Road m l h F G) (big : 2≤l) (oi : 1≤i) (ai : Ahead F h i) (top : i≤m) : l<G i := by
  apply Int.lt_of_not_ge; intro le
  have li := r.beyond big oi ai top
  have oo := r.oddBack ai li top
  have bi := r.bwd i oi top
  have fg := r.link (G i) i (by omega) (by omega) oi top
  by_cases g2 : 2≤G i
  · have ch := r.two (s := G i) g2 le
    have fp := r.link (G i-1) i (by omega) (by omega) oi top
    have := rgtLe F h (G i-1); have := rgtLe F h (G i); have := lftLe G l i
    exact (ch.add r (c := i) (e := 2) (by omega) top (by omega) (by omega) (by omega) (by omega)).shut r
      (by rw [ai.free]; omega)
  have hit : i≤F 1 := (r.link 1 i (by omega) (by omega) oi top).2 (by omega)
  have o1 : (F 1-1)%2=1 := by
    by_cases z : (F 1-1)%2=0
    · have := r.beyond big (show (1:Int)≤1 by omega) ⟨by have := ai.1; omega,z⟩ (by omega); omega
    · omega
  have o2 : (F 2-2)%2=1 := by
    by_cases z : (F 2-2)%2=0
    · have := r.beyond big (show (1:Int)≤2 by omega) ⟨by have := ai.1; omega,z⟩ (by omega); omega
    · omega
  have m12 := r.mono (show (1:Int)≤1 by omega) (show (1:Int)≤2 by omega) (by omega)
  have m2i := r.mono (show (1:Int)≤2 by omega) (show 2≤i by omega) top
  have fi := r.fwd i oi top
  have all := r.costFour (show (1:Int)≤1 by omega) (show (1:Int)<2 by omega) (show 2<i by omega)
    (show i<F 1+1 by omega) (show F 1+1≤m by omega)
  rw [ite_eq_left (show F 1+1≤F i by omega),ite_eq_left (show F 1+1≤F 2 by omega),
    ite_eq_left (show 2≤F 1 by omega),ai.free,lftNear (show 1≤l by omega),lftNear (show 2≤l by omega)] at all
  have := lftLe G l (F 1+1); have := rgtLe F h (F 1+1)
  have := lftLe G l i; have := rgtLe F h 1; have := rgtLe F h 2
  unfold alt at all
  omega

/-- From two boundaries near the left end no walk reaches a full right mark,
unless it is within the radius of the first step, at even distance. -/
theorem parity (r : Road m l h F G) (big : 2≤l) (oi : 1≤i) (ai : Ahead F h i) (top : i≤m)
    (s2 : 2≤s) (sl : s≤l) : F s<i ∧ i≤F (F s) ∧ (i-F s)%2=0 ∧ (F s-s)%2=1 := by
  have li := r.beyond big oi ai top
  have gi := r.past big oi ai top
  have oo := r.oddBack ai li top
  have hi := ai.1
  have ls := r.link s i (by omega) (by omega) oi top
  have fs := r.fwd s (by omega) (by omega)
  have ns (u : Int) (u1 : 1≤u) (ul : u≤l) : (F u-u)%2=1 := by
    by_cases z : (F u-u)%2=0
    · have := r.beyond big u1 ⟨by omega,z⟩ (by omega); omega
    · omega
  have o1 := ns s (by omega) sl
  have o0 := ns (s-1) (by omega) (by omega)
  have up := r.mono (show 1≤s-1 by omega) (show s-1≤s by omega) (by omega)
  refine ⟨by omega,?_⟩
  apply Classical.byContradiction; intro no
  have := rgtLe F h (s-1); have := rgtLe F h s; have := lftLe G l (F s)
  exact r.walk ai top oo (i-F s).toNat (F s) s _ (Nat.le_refl _)
    ((r.two s2 sl).add r (c := F s) (e := 2) (by omega) (by omega) (Int.le_refl _) o1 (by omega)
      (by omega)) (by omega) (by omega) fun e => no ⟨e.1,e.2,o1⟩

theorem small (r : Road m l h F G) (oi : 1≤i) (ai : Ahead F h i) (top : i≤m) : l≤1 := by
  apply Int.le_of_not_gt; intro big
  have li := r.beyond big oi ai top
  have gi := r.past big oi ai top
  have oo := r.oddBack ai li top
  have hi := ai.1
  obtain ⟨p1,p2,p3,p4⟩ := r.parity big oi ai top (s := l) (by omega) (Int.le_refl _)
  have up := r.mono (show 1≤l by omega) (show l≤l+1 by omega) (by omega)
  have lx := r.link (l+1) i (by omega) (by omega) oi top
  have fl := r.fwd l (by omega) (by omega)
  have bx := r.bwd (l+1) (by omega) (by omega)
  have gx : G (l+1)≤l := (r.link l (l+1) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
  have on : F (l+1)≠F l := by
    intro e
    have := r.past big (show 1≤l+1 by omega) ⟨by omega,by omega⟩ (by omega)
    omega
  have far := r.mono (show 1≤F l by omega) (show F l≤F l+1 by omega) (by omega)
  have q1 := lftLe G l (l+1); have q2 := rgtLe F h (l+1)
  have q3 := lftLe G l (F l+1); have q4 := rgtLe F h (F l+1)
  have q5 := lftLe G l i
  -- any chain that ends at l+1 with one full mark goes on to i
  have go (L : List Int) (z : Int) (ch : Chain m l h F G L z (l+1) 2) (skip : z=0 ∨ z≤l) : False := by
    have lo := ch.low
    have ky := ch.add r (c := F l+1) (e := 2) (by omega) (by omega) (by omega) (by omega)
      (by
        by_cases z0 : z=0
        · exact Or.inl z0
        · have := r.mono (show 1≤z by omega) (show z≤l by omega) (by omega); omega) (by omega)
    exact (ky.add r (c := i) (e := 2) (by omega) top (by omega) (by omega) (by omega) (by omega)).shut r
      (by rw [ai.free]; omega)
  by_cases bm : (l+1-G (l+1))%2=0
  · exact go _ 0 (r.one (by omega) (by omega) (by rw [Behind.free ⟨by omega,bm⟩]; omega)) (Or.inl rfl)
  by_cases g2 : 2≤G (l+1)
  · have ch := r.two (s := G (l+1)) g2 gx
    have hit := (r.link (G (l+1)) (l+1) (by omega) (by omega) (by omega) (by omega)).2 (Int.le_refl _)
    have sk := r.link (G (l+1)-1) (l+1) (by omega) (by omega) (by omega) (by omega)
    have := rgtLe F h (G (l+1)-1); have := rgtLe F h (G (l+1))
    exact go _ _ (ch.add r (c := l+1) (e := 2) (by omega) (by omega) hit (by omega) (by omega)
      (by omega)) (Or.inr gx)
  obtain ⟨_,_,t3,t4⟩ := r.parity big oi ai top (s := l-1) (by omega) (by omega)
  omega

/-! ### The mirror image -/

def flipF (m : Int) (G : Int → Int) (i : Int) : Int := m+1-G (m+1-i)

theorem sumSwap (g : Int → Int → Int) (M : List Int) : ∀ L : List Int,
    (L.map fun c => (M.map fun i => g c i).sum).sum=(M.map fun i => (L.map fun c => g c i).sum).sum
  | [] => by induction M with | nil => rfl | cons i M ih => rw [List.map_cons,List.sum_cons,←ih]; rfl
  | c::L => by
    have add (u v : Int → Int) : (M.map u).sum+(M.map v).sum=(M.map fun i => u i+v i).sum := by
      induction M with
      | nil => rfl
      | cons i M ih => simp only [List.map_cons,List.sum_cons]; omega
    simp only [List.map_cons,List.sum_cons]
    rw [sumSwap g M L,add]

theorem swapToll (link : ∀ i j, 1≤i → i≤m → 1≤j → j≤m → (j≤F i ↔ G j≤i)) (rng : ∀ i, i∈L → 1≤i ∧ i≤m) :
    toll (flipF m G) (flipF m F) (m-h) (m-l) L=toll F G l h (L.map fun i => m+1-i).reverse := by
  have scale (u v : Int → Int) (M : List Int) : (M.map fun c => u c+4*v c).sum=(M.map u).sum+4*(M.map v).sum := by
    induction M with
    | nil => rfl
    | cons i M ih => simp only [List.map_cons,List.sum_cons]; omega
  unfold toll ties
  simp only [List.map_reverse,List.sum_reverse_int,List.map_map,Function.comp_def]
  rw [scale,scale,sumSwap]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
    unfold lft rgt flipF; omega
  · refine congrArg (4*List.sum ·) (List.map_congr_left fun c hc => congrArg List.sum (List.map_congr_left fun i hi => ?_))
    have := rng c hc; have := rng i hi
    have := link (m+1-i) (m+1-c) (by omega) (by omega) (by omega) (by omega)
    unfold alt flipF; omega
theorem mirror (r : Road m l h F G) : Road m (m-h) (m-l) (flipF m G) (flipF m F) where
  fwd := by intro i a b; have := r.bwd (m+1-i) (by omega) (by omega); unfold flipF; omega
  bwd := by intro i a b; have := r.fwd (m+1-i) (by omega) (by omega); unfold flipF; omega
  link := by
    intro i j a b c d
    have := r.link (m+1-j) (m+1-i) (by omega) (by omega) (by omega) (by omega)
    unfold flipF; omega
  low := by have := r.high; omega
  high := by have := r.low; omega
  left := by
    intro big
    have hm := r.high
    have a := r.right (h+1) (by omega) (by omega) (by omega)
    have := (r.link (h+1) m (by omega) (by omega) (by omega) (by omega)).1 (by omega)
    unfold flipF; rw [Int.add_sub_cancel]; omega
  right := by
    intro i a b c
    have hit := r.within (show (1:Int)≤1 by omega) (show 1≤l by omega) (show m+1-i≤l by omega)
    have := (r.link 1 (m+1-i) (by omega) (by omega) (by omega) (by omega)).1 hit
    have := r.bwd (m+1-i) (by omega) (by omega)
    unfold flipF; omega
  cost := by
    intro L d ne
    rw [swapToll r.link d.2]
    refine r.cost _ ⟨?_,fun i hi => ?_⟩ (by simpa using ne)
    · rw [List.pairwise_reverse,List.pairwise_map]
      exact d.1.imp fun lt => by omega
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hi)
      have := d.2 u hu; omega

theorem mirrorAhead (bj : Behind G l j) : Ahead (flipF m G) (m-l) (m+1-j) := by
  obtain ⟨a,b⟩ := bj
  refine ⟨by omega,?_⟩
  unfold flipF; rw [show m+1-(m+1-j)=j by omega]; omega

theorem smallT (r : Road m l h F G) (oj : 1≤j) (bj : Behind G l j) (top : j≤m) : m-h≤1 :=
  r.mirror.small (i := m+1-j) (by omega) (mirrorAhead bj) (by omega)

/-! ### No full marks -/

theorem next (r : Road m l h F G) (none : ∀ u, 1≤u → u≤m → ¬Ahead F h u) (lo : 1≤i) (lt : i<j)
    (top : j≤h) : F i<F j := by
  have hm := r.high
  have a := r.mono lo (show i≤i+1 by omega) (by omega)
  have b := r.mono (show 1≤i+1 by omega) (show i+1≤j by omega) (by omega)
  have p := none i lo (by omega); have q := none (i+1) (by omega) (by omega)
  unfold Ahead at p q
  omega

/-- A long reach grows toward the right end. -/
theorem tail (r : Road m l h F G) (none : ∀ u, 1≤u → u≤m → ¬Ahead F h u) (lo : 1≤i)
    (top : i≤m) (far : i+2≤F i) : h≤m-3 := by
  have hm := r.high
  by_cases near : h<i
  · have := r.right i lo near top
    -- the last boundary has at least two before it, hence three or it lies near the left end
    omega
  · have up : ∀ k : Nat, i+k≤h → F i+k≤F (i+k) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro le
        have b := r.next none (show 1≤i+(k:Int) by omega) (show i+(k:Int)<i+((k+1:Nat):Int) by omega) le
        omega
    have a := up (h-i).toNat (by omega)
    have p := none i lo top
    have b := r.fwd h (by omega) (by omega)
    rw [show i+((h-i).toNat:Int)=h by omega] at a
    unfold Ahead at p
    omega

/-- Three boundaries near each end are too many. -/
theorem crowded (r : Road m l h F G) (none : ∀ u, 1≤u → u≤m → ¬Ahead F h u) (big : 3≤l)
    (big' : h≤m-3) : False := by
  have hm := r.high
  have od (u : Int) (lo : 1≤u) (hi : u≤h) : (F u-u)%2=1 := by
    have := none u lo (by omega); unfold Ahead at this; omega
  by_cases many : h+2≤l
  · have ch := r.two (s := h+2) (by omega) many
    rw [show h+2-1=h+1 by omega,rgtNear (show h<h+1 by omega)] at ch
    exact ch.shut r (by rw [rgtNear (by omega)]; decide)
  by_cases single : h+1=l
  · have o1 := od 1 (by omega) (by omega)
    have w := r.left (by omega)
    have g := r.next none (show (1:Int)≤1 by omega) (show (1:Int)<2 by omega) (by omega)
    have f2 := r.fwd 2 (by omega) (by omega)
    have fv := r.right (F 1) (by omega) (by omega) (by omega)
    have all := r.costFour (show (1:Int)≤1 by omega) (show (1:Int)<2 by omega) (show 2<F 1 by omega)
      (show F 1<F 1+1 by omega) (show F 1+1≤m by omega)
    rw [ite_eq_left (show F 1+1≤F (F 1) by omega),ite_eq_left (show F 1+1≤F 2 by omega),
      ite_eq_left (Int.le_refl _),ite_eq_left (show 2≤F 1 by omega),lftNear (show 1≤l by omega),
      lftNear (show 2≤l by omega),rgtNear (show h<F 1 by omega),rgtNear (show h<F 1+1 by omega)] at all
    have := lftLe G l (F 1+1); have := lftLe G l (F 1)
    have := rgtLe F h 1; have := rgtLe F h 2
    unfold alt at all
    omega
  -- a chain that enters the right end before the last boundary
  have fin (y y' : Int) (L : List Int) (ch : Chain m l h F G L y' y 2) (yh : y≤h) (gap : F y'<F y)
      (over : h<F y) (rest : F y<m) : False := by
    have lo := ch.low
    have o := od y (by omega) yh
    have fy := r.right (F y) (by omega) over (by omega)
    have q1 := rgtLe F h y; have q2 := lftLe G l (F y); have q3 := lftLe G l (F y+1)
    have c1 := ch.add r (c := F y) (e := 2) (by omega) (by omega) (Int.le_refl _) o (Or.inr gap) (by omega)
    exact (c1.add r (c := F y+1) (e := 3) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [rgtNear over]; omega)).shut r (by rw [rgtNear (by omega)]; decide)
  -- two interlaced walks
  have go : ∀ n : Nat, ∀ y y' z z' L L', (h-z).toNat≤n →
      Chain m l h F G L y' y 2 → Chain m l h F G L' z' z 2 → y<z → z<F y → z≤h →
      F y'<F y → F z'<F z → False := by
    intro n
    induction n with
    | zero =>
      intro y y' z z' L L' small cy cz lt mid zh s1 s2
      have ly := cy.low; have lz := cz.low
      have up := r.next none (show 1≤y by omega) lt zh
      have fz := r.fwd z (by omega) (by omega)
      by_cases e : F z=m
      · by_cases q : F y≤h
        · omega
        · exact fin y y' L cy (by omega) s1 (by omega) (by omega)
      · exact fin z z' L' cz zh s2 (by omega) (by omega)
    | succ n ih =>
      intro y y' z z' L L' small cy cz lt mid zh s1 s2
      have ly := cy.low; have lz := cz.low
      have up := r.next none (show 1≤y by omega) lt zh
      have fz := r.fwd z (by omega) (by omega)
      by_cases out : F z≤h
      · have q1 := rgtLe F h y; have q2 := lftLe G l (F y)
        have q3 := rgtLe F h z; have q4 := lftLe G l (F z)
        have u1 := r.next none (show 1≤y by omega) (show y<F y by omega) (by omega)
        have u2 := r.next none (show 1≤z by omega) mid (by omega)
        have u3 := r.next none (show 1≤z by omega) (show z<F z by omega) out
        exact ih (F y) y (F z) z _ _ (by omega)
          (cy.add r (by omega) (by omega) (Int.le_refl _) (od y (by omega) (by omega)) (Or.inr s1) (by omega))
          (cz.add r (by omega) (by omega) (Int.le_refl _) (od z (by omega) (by omega)) (Or.inr s2) (by omega))
          up u2 out u1 u3
      by_cases e : F z=m
      · by_cases q : F y≤h
        · have := r.next none (show 1≤z by omega) mid q
          have := r.fwd (F y) (by omega) (by omega)
          omega
        · exact fin y y' L cy (by omega) s1 (by omega) (by omega)
      · exact fin z z' L' cz zh s2 (by omega) (by omega)
  have c1 := r.two (s := l-1) (by omega) (by omega)
  have c2 := r.two (s := l) (by omega) (Int.le_refl _)
  have e1 := rgtLe F h (l-1-1); have e2 := rgtLe F h (l-1)
  have u1 := r.next none (show 1≤l-1-1 by omega) (show l-1-1<l-1 by omega) (by omega)
  have u2 := r.next none (show 1≤l-1 by omega) (show l-1<l by omega) (by omega)
  have w := r.within (show 1≤l-1-1 by omega) (show l-1-1≤l by omega) (Int.le_refl l)
  exact go (h-l).toNat (l-1) (l-1-1) l (l-1) _ _ (Nat.le_refl _)
    ⟨c1.desc,c1.head,c1.low,by have := c1.cost; omega⟩ ⟨c2.desc,c2.head,c2.low,by have := c2.cost; omega⟩
    (by omega) (by omega) (by omega) u1 u2

theorem unmirror (none : ∀ u, 1≤u → u≤m → ¬Behind G l u) :
    ∀ u, 1≤u → u≤m → ¬Ahead (flipF m G) (m-l) u := by
  intro u a b ⟨c,d⟩
  refine none (m+1-u) (by omega) (by omega) ⟨by omega,?_⟩
  unfold flipF at d; omega

theorem plain (r : Road m l h F G) (one : 1≤m) (na : ∀ u, 1≤u → u≤m → ¬Ahead F h u)
    (nb : ∀ u, 1≤u → u≤m → ¬Behind G l u) :
    (∀ i, 1≤i → i<m → F i=i+1) ∧ l+(m-h)≤3 ∧ 1≤l ∧ h<m := by
  have lm := r.low
  have hm := r.high
  have l1 : 1≤l := by
    apply Int.le_of_not_gt; intro z
    have := r.bwd 1 (by omega) one
    exact nb 1 (by omega) one ⟨by omega,by omega⟩
  have t1 : h<m := by
    apply Int.lt_of_not_ge; intro z
    have := r.fwd m one (by omega)
    exact na m one (by omega) ⟨by omega,by omega⟩
  have step (i : Int) (lo : 1≤i) (hi : i<m) : F i=i+1 := by
    have fi := r.fwd i lo (by omega)
    by_cases far : i+2≤F i
    · have a := r.tail na lo (by omega) far
      have g := (r.link i (i+2) lo (by omega) (by omega) (by omega)).1 far
      have b := r.mirror.tail (unmirror nb) (i := m+1-(i+2)) (by omega) (by omega)
        (by unfold flipF; rw [show m+1-(m+1-(i+2))=i+2 by omega]; omega)
      exact (r.crowded na (by omega) a).elim
    · by_cases e : F i=i
      · by_cases q : h<i
        · have := r.right i lo q (by omega); omega
        · exact (na i lo (by omega) ⟨by omega,by omega⟩).elim
      · omega
  refine ⟨step,?_,l1,t1⟩
  -- all boundaries form a chain
  have go : ∀ k : Nat, 1+(k:Int)≤m → ∃ L z, Chain m l h F G L z (1+k)
      (min l (1+k)+(1+(k:Int)-1-min h (1+k-1))) ∧ (z=0 ∨ (1≤z ∧ z+1=1+(k:Int))) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨_,0,r.one (by omega) (by omega) (by rw [lftNear (by omega)]; omega),Or.inl rfl⟩
    | succ k ih =>
      intro le
      obtain ⟨L,z,ch,hz⟩ := ih (by omega)
      have s := step (1+k) (by omega) (by omega)
      refine ⟨_,_,ch.add r (c := 1+((k+1:Nat):Int)) (by omega) le (by omega) (by omega) ?_ ?_,
        Or.inr ⟨by omega,by omega⟩⟩
      · rcases hz with h | ⟨a,b⟩
        · exact Or.inl h
        · have := step z a (by omega); omega
      · have := rgtLe F h (1+k); have := lftLe G l (1+((k+1:Nat):Int))
        by_cases a : h<1+(k:Int)
        · rw [rgtNear a]
          by_cases b : 1+((k+1:Nat):Int)≤l
          · rw [lftNear b]; omega
          · omega
        · by_cases b : 1+((k+1:Nat):Int)≤l
          · rw [lftNear b]; omega
          · omega
  obtain ⟨L,z,ch,_⟩ := go (m-1).toNat (by omega)
  rw [show 1+((m-1).toNat:Int)=m by omega] at ch
  apply Int.le_of_not_gt; intro big
  exact ch.shut r (by rw [rgtNear t1]; omega)

/-- Before the first full left mark each boundary reaches back exactly one. -/
theorem steady (r : Road m l h F G) (l1 : l=1) (cap : a≤m) (none : ∀ u, 1≤u → u≤a → ¬Behind G l u) :
    ∀ k : Nat, 2+(k:Int)≤a → G (2+k)=1+k := by
  intro k
  induction k with
  | zero =>
    intro le
    have := r.bwd 2 (by omega) (by omega)
    have := none 2 (by omega) (by omega)
    unfold Behind at this
    rw [show (2:Int)+((0:Nat):Int)=2 by omega]
    omega
  | succ k ih =>
    intro le
    have b := r.bwd (2+((k+1:Nat):Int)) (by omega) (by omega)
    have n := none (2+((k+1:Nat):Int)) (by omega) (by omega)
    have up : G (2+k)≤G (2+((k+1:Nat):Int)) := by
      have c := r.link (G (2+((k+1:Nat):Int))) (2+((k+1:Nat):Int)) b.1 (by omega) (by omega) (by omega)
      exact (r.link _ (2+k) b.1 (by omega) (by omega) (by omega)).1 (by omega)
    unfold Behind at n
    omega

theorem steadyF (r : Road m l h F G) (t1 : h=m-1) (lo : 1≤a) (none : ∀ u, a≤u → u≤m → ¬Ahead F h u)
    (hi : a≤i) (lt : i<m) : F i=i+1 := by
  have s := r.mirror.steady (a := m+1-a) (by omega) (by omega) (by
    intro u p q ⟨c,d⟩
    refine none (m+1-u) (by omega) (by omega) ⟨by omega,?_⟩
    unfold flipF at d; omega) (m-1-i).toNat (by omega)
  unfold flipF at s
  rw [show m+1-(2+((m-1-i).toNat:Int))=i by omega] at s
  omega

/-- The shape of the boundaries of a best word on a path. If more than one
boundary is near one end, then exactly two are, and exactly one is near the
other end. -/
theorem shape (r : Road m l h F G) (one : 1≤m) :
    ((∀ i, 1≤i → i<m → F i=i+1) ∧ (2≤l → h=m-1) ∧ (h≤m-2 → l=1)) ∨
    (l=1 ∧ h=m-1 ∧ ∃ o, 1≤o ∧ o<m ∧ (F o=o ∨ (F o=o+2 ∧ o+2≤m)) ∧
      ∀ i, 1≤i → i<m → i≠o → F i=i+1) := by
  have lm := r.low
  have hm := r.high
  -- the last boundary has a mark on the right unless it is near the end
  have first (z : l=0) : Behind G l 1 := ⟨by omega,by have := r.bwd 1 (by omega) one; omega⟩
  have final (z : h=m) : Ahead F h m := ⟨by omega,by have := r.fwd m one (by omega); omega⟩
  by_cases someA : ∃ i, (1≤i ∧ i≤m) ∧ Ahead F h i
  · by_cases someB : ∃ j, (1≤j ∧ j≤m) ∧ Behind G l j
    · obtain ⟨j',jr',bj'⟩ := someB
      obtain ⟨i,⟨ir,ai⟩,mi⟩ := maximum (u := m) someA fun _ q => q.1.2
      obtain ⟨j0,⟨jr0,bj0⟩,mj0⟩ := maximum (p := fun x => (1≤-x ∧ -x≤m) ∧ Behind G l (-x)) (u := 0)
        ⟨-j',by rw [Int.neg_neg]; exact ⟨jr',bj'⟩⟩ fun _ q => by omega
      generalize je : -j0=j at *
      have mj (y : Int) (q : (1≤y ∧ y≤m) ∧ Behind G l y) : j≤y := by
        have := mj0 (-y) (by rw [Int.neg_neg]; exact q); omega
      have l1 := r.small ir.1 ai ir.2
      have t1 := r.smallT jr0.1 bj0 jr0.2
      have le : l=1 := by
        apply Int.le_antisymm l1; apply Int.le_of_not_gt; intro z
        have := r.order (show (1:Int)≤1 by omega) (first (by omega)) ai ir.2 one; omega
      have te : h=m-1 := by
        have : h≠m := by
          intro z
          have := r.order jr0.1 bj0 (final z) (by omega) jr0.2; omega
        omega
      have ord := r.order jr0.1 bj0 ai ir.2 jr0.2
      have back (u : Int) (lo : 2≤u) (lt : u<j) : G u=u-1 := by
        have := r.steady le (a := j-1) (by omega) (fun v p q w => by
          have := mj v ⟨⟨p,by omega⟩,w⟩; omega) (u-2).toNat (by omega)
        rw [show 2+((u-2).toNat:Int)=u by omega] at this; omega
      have front (u : Int) (lo : i<u) (lt : u<m) : F u=u+1 :=
        r.steadyF te (a := i+1) (by omega) (fun v p q w => by
          have := mi v ⟨⟨by omega,q⟩,w⟩; omega) (by omega) lt
      -- before j each boundary reaches the next one
      have reach (u : Int) (lo : 1≤u) (lt : u+1<j) : u+1≤F u :=
        (r.link u (u+1) lo (by omega) (by omega) (by omega)).2 (by have := back (u+1) (by omega) lt; omega)
      have stop (u : Int) (lo : 1≤u) (lt : u+2<j) : F u≤u+1 := by
        apply Int.le_of_not_gt; intro q
        have := (r.link u (u+2) lo (by omega) (by omega) (by omega)).1 (by omega)
        have := back (u+2) (by omega) lt
        omega
      have fi := r.fwd i ir.1 ir.2
      have even := ai.2
      right
      refine ⟨le,te,i,ir.1,by omega,?_,?_⟩
      · by_cases c1 : j=i+1
        · have : ¬j≤F i := by
            intro hit
            have q1 := lftLe G l i; have q2 := rgtLe F h j
            exact ((r.one (b := i) (k := 0) ir.1 ir.2 (by omega)).add r (c := j) (e := 4) (by omega) jr0.2 hit
              (by omega) (Or.inl rfl) (by rw [ai.free,bj0.free]; decide)).shut r (by omega)
          omega
        by_cases c2 : j=i+2
        · have q := r.mono ir.1 (show i≤i+1 by omega) (by omega)
          have := front (i+1) (by omega) (by omega)
          omega
        · have q := stop i ir.1 (by omega)
          omega
      · intro u lo lt ne
        by_cases c : i<u
        · exact front u c lt
        have p := reach u lo (by omega)
        by_cases c2 : u+2<j
        · have := stop u lo c2; omega
        -- u = i-1 and j = i+1, and i does not reach j
        have : ¬j≤F i := by
          intro hit
          have q1 := lftLe G l i; have q2 := rgtLe F h j
          exact ((r.one (b := i) (k := 0) ir.1 ir.2 (by omega)).add r (c := j) (e := 4) (by omega) jr0.2 hit
            (by omega) (Or.inl rfl) (by rw [ai.free,bj0.free]; decide)).shut r (by omega)
        have := r.mono lo (show u≤i by omega) ir.2
        omega
    · left
      obtain ⟨i,ir,ai⟩ := someA
      have nb (u : Int) (p : 1≤u) (q : u≤m) : ¬Behind G l u := fun w => someB ⟨u,⟨p,q⟩,w⟩
      have le : l=1 := by
        have := r.small ir.1 ai ir.2
        apply Int.le_antisymm this; apply Int.le_of_not_gt; intro z
        exact nb 1 (by omega) one (first (by omega))
      have st (u : Int) (lo : 1≤u) (lt : u<m) : F u=u+1 := by
        have back (v : Int) (lo : 2≤v) (hi : v≤m) : G v=v-1 := by
          have := r.steady le (a := m) (by omega) nb (v-2).toNat (by omega)
          rw [show 2+((v-2).toNat:Int)=v by omega] at this; omega
        have a := (r.link u (u+1) lo (by omega) (by omega) (by omega)).2 (by have := back (u+1) (by omega) (by omega); omega)
        have f := r.fwd u lo (by omega)
        have : ¬u+2≤F u := by
          intro w
          have := (r.link u (u+2) lo (by omega) (by omega) (by omega)).1 w
          have := back (u+2) (by omega) (by omega); omega
        omega
      exact ⟨st,by omega,fun _ => le⟩
  · have na (u : Int) (p : 1≤u) (q : u≤m) : ¬Ahead F h u := fun w => someA ⟨u,⟨p,q⟩,w⟩
    left
    by_cases someB : ∃ j, (1≤j ∧ j≤m) ∧ Behind G l j
    · obtain ⟨j,jr,bj⟩ := someB
      have t1 := r.smallT jr.1 bj jr.2
      have te : h=m-1 := by
        have : h≠m := fun z => na m one (by omega) (final z)
        omega
      exact ⟨fun u lo lt => r.steadyF te (a := 1) (by omega) na lo lt,fun _ => te,by omega⟩
    · have p := r.plain one na fun u p q w => someB ⟨u,⟨p,q⟩,w⟩
      exact ⟨p.1,by omega,by omega⟩

end Road
end EqualRuns.Word.Cut.Path
