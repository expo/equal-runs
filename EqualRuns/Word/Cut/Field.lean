import EqualRuns.Word.Cut.Grid

/-!
Where the even marks can lie, and a stretch of one full period on which
every boundary has the same odd number of boundaries within the radius.
-/
namespace EqualRuns.Word.Cut
variable {m n q a b c d i j u v w x y z e h : Int} {F G : Int → Int} {T : Int → Prop}

namespace Tight

/-- From a mark at j, extend a chain by farthest steps until it can end at the mark i. -/
theorem walk (t : Tight m F G) (left : Behind G j) (right : Ahead F i) (cap : F i<j+m)
    (k : Nat) : ∀ b z T, (i-b).toNat ≤ k → Chain F j j z b T → F z≤b → b≤i →
      ¬(i≤F b ∧ (i-b)%2=0) → Low F := by
  have r := t.toReach
  induction k with
  | zero =>
    intro b z T small _ _ le no
    have := r.self b
    exact (no ⟨by omega,by omega⟩).elim
  | succ k ih =>
    intro b z T small ch skip le no
    have sb := r.self b
    have start := (ch.inside _ ch.start).2
    by_cases eq : i=b
    · exact (no ⟨by omega,by omega⟩).elim
    have capB := r.mono le
    by_cases mb : Ahead F b
    · by_cases bj : b=j
      · subst b; exact (t.lone mb left).elim
      · exact t.opened ch (by omega) (by omega) (Or.inr left) (Or.inl mb)
    unfold Ahead at mb
    by_cases near : i≤F b
    · exact t.opened (ch.extend r (by omega) near (by omega) (by omega) (by omega))
        (by omega) cap (Or.inr left) (Or.inl right)
    by_cases last : i≤F (F b) ∧ (i-F b)%2=0
    · have kx := ch.extend r (c := b+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have grow := r.mono (show b≤b+1 by omega)
      by_cases stay : F (b+1)=F b
      · exact t.opened kx (by omega) (by omega) (Or.inr left) (Or.inl (by unfold Ahead; omega))
      have ky := kx.extend r (c := F b+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hit := r.mono (show F b≤F b+1 by omega)
      have odd : ¬Behind G i := fun e => t.lone right e
      unfold Behind at odd
      have far : b<G i := by
        apply Int.lt_of_not_ge; intro h
        exact near ((r.link b i).2 h)
      have skip' := r.before (show b+1<G i by omega)
      exact t.opened (ky.extend r (c := i) (by omega) (by omega) (by omega) skip' (by omega))
        (by omega) cap (Or.inr left) (Or.inl right)
    · exact ih (F b) b _ (by omega)
        (ch.extend r (by omega) (Int.le_refl _) (by omega) (by omega) (by omega))
        (Int.le_refl _) (by omega) last

theorem ahead (t : Tight m F G) (left : Behind G j) (right : Ahead F i) (le : j≤i)
    (cap : F i<j+m) : Low F ∨ (j<i ∧ i≤F j ∧ (i-j)%2=0) := by
  by_cases eq : i=j
  · subst i; exact (t.lone right left).elim
  by_cases yes : i≤F j ∧ (i-j)%2=0
  · exact Or.inr ⟨by omega,yes⟩
  · have := t.toReach.before (show G j-1<G j by omega)
    exact Or.inl (t.walk left right cap (i-j).toNat j (G j-1) _ (Nat.le_refl _)
      (Chain.single F j j _) (by omega) le yes)

/-- Neighbors of opposite color that both carry a mark. -/
theorem pair (t : Tight m F G) (lt : a<b) (hit : b≤F a) (other : (b-a)%2=1)
    (left : Ahead F a ∨ Behind G a) (right : Ahead F b ∨ Behind G b) : Low F := by
  have r := t.toReach
  have k := (Chain.single F a a (G a-1)).extend r lt hit other
    (by have := r.before (show G a-1<G a by omega); omega) (by omega)
  have := r.mono hit
  have := r.short a
  exact t.opened k lt (by omega) left right

/-- A backward mark before a forward mark within the radius. -/
theorem reversed (t : Tight m F G) (left : Behind G j) (right : Ahead F i) (lt : j<i)
    (hit : i≤F j) (even : (i-j)%2=0) : Low F := by
  have r := t.toReach
  apply Classical.byContradiction; intro no
  have oi : ¬Behind G i := fun e => t.lone right e
  have oj : ¬Ahead F j := fun e => t.lone e left
  have gi := (r.link j i).1 hit
  have b1 : i≤F (j-1) := (r.link _ _).2 (by unfold Behind at oi; omega)
  have aa : ¬Ahead F (j-1) := fun e =>
    no (t.pair (show j-1<j by omega) (by omega) (by omega) (Or.inl e) (Or.inr left))
  have ab : ¬Behind G (j-1) := fun e =>
    no (t.pair (show j-1<j by omega) (by omega) (by omega) (Or.inr e) (Or.inr left))
  have mj := r.mono (show j-1≤j by omega)
  have mi := r.mono (Int.le_of_lt lt)
  have sh := r.short (j-1)
  have ev := r.even
  -- the first boundary past the radius of j-1
  have cap : F (F (j-1)+1) < j-1+m := by
    apply Int.lt_of_not_ge; intro ge
    have f := r.first (i := F (j-1)+1) (j := j-1+m) (by rw [Int.add_sub_cancel]; exact sh) ge
    rw [r.wrapG] at f
    unfold Ahead at aa; unfold Behind at ab
    omega
  have ci := r.mono (show i≤F (j-1)+1 by omega)
  unfold Ahead at right aa oj; unfold Behind at left ab oi
  generalize bEq : F (j-1)+1 = b at *
  have all := t.finite (a := j-1) (L := [j-1,j,i,b]) (by simp; omega) (by simp; omega) (by simp) (by
    have c1 : share m F G [j-1,j,i,b] (j-1)≤ -2 := by simp [share,alt,odd]; omega
    have c2 : share m F G [j-1,j,i,b] j≤1 := by simp [share,alt,odd]; omega
    have c3 : share m F G [j-1,j,i,b] i≤ -1 := by simp [share,alt,odd]; omega
    have c4 : share m F G [j-1,j,i,b] b≤2 := by simp [share,alt,odd]; omega
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  have := all (j+1) (by omega) (by omega)
  simp at this
  omega

/-- Every forward mark precedes every backward mark within the radius, at even distance. -/
theorem order (t : Tight m F G) (no : ¬Low F) (left : Behind G j) (right : Ahead F i) :
    ∃ c, i+c*m<j ∧ j≤F (i+c*m) ∧ (j-(i+c*m))%2=0 := by
  have r := t.toReach
  have p := r.pos
  have lo := Int.emod_nonneg (i-j) (show m≠0 by omega)
  have hi := Int.emod_lt_of_pos (i-j) p
  have e := Int.emod_add_mul_ediv (i-j) m
  rw [Int.mul_comm] at e
  generalize (i-j)/m = c at e
  have at' : i+(-c)*m = j+(i-j)%m := by rw [Int.neg_mul]; omega
  have sh (c : Int) : Ahead F (i+c*m) := by
    unfold Ahead at *; rw [r.wraps]; omega
  by_cases cap : F (i+(-c)*m)<j+m
  · rcases t.ahead left (sh (-c)) (by omega) cap with h | ⟨a,b,c⟩
    · exact (no h).elim
    · exact (no (t.reversed left (sh _) a b c)).elim
  · have next : i+(-c-1)*m = i+(-c)*m-m := by rw [Int.sub_mul,Int.one_mul]; omega
    have hit : j≤F (i+(-c-1)*m) := by
      have := r.wrap (i+(-c-1)*m)
      rw [show i+(-c-1)*m+m = i+(-c)*m by omega] at this
      omega
    refine ⟨-c-1,by omega,hit,?_⟩
    apply Classical.byContradiction; intro o
    exact no (t.pair (by omega) hit (by omega) (Or.inl (sh _)) (Or.inr left))

end Tight

/-- From q for one period, every boundary reaches exactly n further ones. -/
structure Flat (m : Int) (F : Int → Int) (q n : Int) : Prop where
  other : n%2=1
  one : 1≤n
  hit : ∀ k, 0≤k → k<m → k+n<m → F (q+k)=q+k+n
  past : ∀ k, 0≤k → k<m → m≤k+n → q+m≤F (q+k)

namespace Tight

/-- Marks outside one period do not matter. -/
theorem stretch (r : Reach m F G) (start : ¬Ahead F q)
    (none : ∀ u, q≤u → u<q+m → F u<q+m → ¬Ahead F u)
    (nil : ∀ v, q<v → v≤q+m → q≤G v → ¬Behind G v) : Flat m F q (F q-q) := by
  have sq := r.self q
  have nq := r.near q
  unfold Ahead at start
  have hit : ∀ k : Nat, (k:Int)+(F q-q)<m → F (q+k)=q+k+(F q-q) := by
    intro k
    induction k with
    | zero => intro _; rw [show q+((0:Nat):Int)=q by omega]; omega
    | succ k ih =>
      intro lt
      have up := r.mono (show q+(k:Int)≤q+((k+1:Nat):Int) by omega)
      have a : F (q+((k+1:Nat):Int)) ≠ F (q+k) := by
        intro eq
        have := none (q+((k+1:Nat):Int)) (by omega) (by omega) (by omega)
        unfold Ahead at this; omega
      apply Classical.byContradiction; intro ne
      have g := r.first (i := q+((k+1:Nat):Int)) (j := F (q+k)+2)
        (by rw [show q+((k+1:Nat):Int)-1=q+k by omega]; omega) (by omega)
      have := nil (F (q+k)+2) (by omega) (by omega) (by omega)
      unfold Behind at this; omega
  refine ⟨by omega,by omega,?_,?_⟩
  · intro k lo _ lt
    have := hit k.toNat (by omega)
    rwa [Int.toNat_of_nonneg lo] at this
  · intro k lo hi ge
    let s := m-(F q-q)-1
    have at' := hit s.toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at at'
    have up' := r.mono (show q+s≤q+(s+1) by omega)
    have up2 := r.mono (show q+(s+1)≤q+k by omega)
    apply Int.le_of_not_gt; intro lt
    have := none (q+(s+1)) (by omega) (by omega) (by omega)
    unfold Ahead at this; omega

theorem flat (t : Tight m F G) (no : ¬Low F) : ∃ q n, Flat m F q n := by
  have r := t.toReach
  have p := r.pos
  have ev := r.even
  by_cases someB : ∃ j, Behind G j
  · by_cases someA : ∃ i, Ahead F i
    · obtain ⟨j,left⟩ := someB
      obtain ⟨i,right⟩ := someA
      obtain ⟨c,lt,_,_⟩ := t.order no left right
      have sh (i c : Int) (h : Ahead F i) : Ahead F (i+c*m) := by
        unfold Ahead at *; rw [r.wraps]; omega
      obtain ⟨s,⟨sl,sm⟩,top⟩ := maximum (p := fun x => x<j ∧ Ahead F x) (u := j)
        ⟨_,lt,sh i c right⟩ fun _ h => Int.le_of_lt h.1
      -- the lift of s that reaches j is s itself
      have ⟨sj,se⟩ : j≤F s ∧ (j-s)%2=0 := by
        obtain ⟨c,l,h,e⟩ := t.order no left sm
        have := top _ ⟨l,sh s c sm⟩
        by_cases z : c=0
        · subst c; rw [Int.zero_mul,Int.add_zero] at h e; exact ⟨h,e⟩
        have cs : c*m ≤ -m := by
          have := Int.mul_le_mul_of_nonneg_right (show c≤-1 by
            apply Int.le_of_not_gt; intro g
            have := Int.mul_le_mul_of_nonneg_right (show 1≤c by omega) (Int.le_of_lt p)
            omega) (Int.le_of_lt p)
          omega
        have := r.mono h
        have := r.short (s+c*m)
        have := r.self j
        omega
      have start : ¬Ahead F (s+1) := by
        intro h
        obtain ⟨c,_,_,e⟩ := t.order no left h
        have := Int.mul_emod c m 2
        rw [ev,Int.mul_zero,Int.zero_emod] at this
        omega
      refine ⟨s+1,_,stretch r start ?_ ?_⟩
      · intro u lo hi cap h
        obtain ⟨c,l,g,e⟩ := t.order no left h
        have := top _ ⟨l,sh u c h⟩
        have cs : c≤-1 := by
          apply Int.le_of_not_gt; intro g
          have := Int.mul_le_mul_of_nonneg_right (show 0≤c by omega) (Int.le_of_lt p)
          omega
        have cm := Int.mul_le_mul_of_nonneg_right cs (Int.le_of_lt p)
        rw [r.wraps] at g
        omega
      · intro v lo hi g h
        obtain ⟨c,l,w,e⟩ := t.order no h sm
        have cs : c≤0 := by
          apply Int.le_of_not_gt; intro g
          by_cases one : c=1
          · subst c; omega
          have := Int.mul_le_mul_of_nonneg_right (show 2≤c by omega) (Int.le_of_lt p)
          omega
        have cm := Int.mul_le_mul_of_nonneg_right cs (Int.le_of_lt p)
        have := (r.link s v).1 (Int.le_trans w (r.mono (by omega)))
        omega
    · -- only backward marks: the reach grows at every step, and by exactly one
      have up (u : Int) : F u<F (u+1) := by
        have := r.mono (show u≤u+1 by omega)
        apply Int.lt_of_not_ge; intro g
        by_cases h : Ahead F u
        · exact someA ⟨u,h⟩
        · exact someA ⟨u+1,by unfold Ahead at *; omega⟩
      refine ⟨0,_,stretch r (fun h => someA ⟨0,h⟩) (fun u _ _ _ h => someA ⟨u,h⟩) fun v _ _ _ h => ?_⟩
      have far := grows (show G v≤G v-1+m by omega) fun i _ _ => up i
      have := r.wrap (G v-1)
      have := r.back v
      have := r.before (show G v-1<G v by omega)
      exact someA ⟨G v,by unfold Ahead; rw [show F (G v)=v by omega]; exact h⟩
  · -- no backward marks: the reach grows by at most one at every step, and by exactly one
    have down (u : Int) : F (u+1)≤F u+1 := by
      apply Int.le_of_not_gt; intro g
      have g1 := r.first (i := u+1) (j := F u+1) (by rw [Int.add_sub_cancel]; omega) (by omega)
      have g2 := r.first (i := u+1) (j := F u+2) (by rw [Int.add_sub_cancel]; omega) (by omega)
      by_cases h : Behind G (F u+1)
      · exact someB ⟨_,h⟩
      · exact someB ⟨F u+2,by unfold Behind at *; omega⟩
    have nm (u : Int) : ¬Ahead F u := fun h => by
      have far := grows (p := fun i => 2*i-F i) (show u≤u-1+m by omega) fun i _ _ => by have := down i; omega
      have := r.wrap (u-1)
      have g := r.first (i := u) (j := F u) (by omega) (Int.le_refl _)
      exact someB ⟨F u,by unfold Behind; rw [g]; exact h⟩
    exact ⟨0,_,stretch r (nm 0) (fun u _ _ _ => nm u) fun v _ _ _ h => someB ⟨v,h⟩⟩

end Tight
end EqualRuns.Word.Cut
