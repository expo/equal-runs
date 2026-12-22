import EqualRuns.Word.Cut.Field

/-!
In a tight arrangement two consecutive runs exceed the radius, with at
most one exception per period.
-/
namespace EqualRuns.Word.Cut
variable {m n q a b c d i j u v w x y z e h : Int} {F G : Int → Int} {T : Int → Prop}

namespace Flat

theorem reach (f : Flat m F q n) (lo : q≤u) (hi : u<q+m) (le : v≤u+n) (cap : v≤q+m) :
    v≤F u := by
  have a := f.hit (u-q) (by omega) (by omega)
  have b := f.past (u-q) (by omega) (by omega)
  rw [show q+(u-q)=u by omega] at a b
  omega

theorem exact (f : Flat m F q n) (lo : q≤u) (hi : u+n<q+m) : F u=u+n := by
  have := f.one
  have a := f.hit (u-q) (by omega) (by omega) (by omega)
  rw [show q+(u-q)=u by omega] at a
  exact a

/-- Extend a chain to any later index of the period whose distance is odd or more than n. -/
theorem fill (f : Flat m F q n) (r : Reach m F G) {t : Int} (k : Nat) :
    ∀ b z T, (t-b).toNat ≤ k → Chain F a e z b T → F z≤b → q≤b → b<t → t≤q+m → e≤b+1 →
      ((t-b)%2=1 ∨ n+1≤t-b) → ∃ z' T', Chain F a e z' t T' ∧ q≤z' ∧ z'<t := by
  have on := f.one
  have oo := f.other
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro b z T small ch skip lo hi top sec far
    by_cases near : (t-b)%2=1 ∧ t-b≤n
    · exact ⟨b,_,ch.extend r hi (f.reach lo (by omega) (by omega) top) near.1 (by omega) (by omega),lo,hi⟩
    by_cases two : (t-b)%2=0 ∧ t-b≤2*n
    · have c1 := ch.extend r (c := t-n) (by omega) (f.reach lo (by omega) (by omega) (by omega))
        (by omega) (by omega) (by omega)
      have fb := f.exact lo (show b+n<q+m by omega)
      exact ⟨t-n,_,c1.extend r (by omega) (f.reach (by omega) (by omega) (by omega) top) (by omega)
        (by omega) (by omega),by omega,by omega⟩
    have c1 := ch.extend r (c := b+1) (by omega) (f.reach lo (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega)
    have fb := f.exact lo (show b+n<q+m by omega)
    have fb1 := f.exact (show q≤b+1 by omega) (show b+1+n<q+m by omega)
    have c2 := c1.extend r (c := b+1+n) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ih (b+1+n) (b+1) _ (by omega) c2 (by omega) (by omega) (by omega) top (by omega) (by omega)

end Flat

namespace Tight

theorem room (r : Reach m F G) (f : Flat m F q n) : 2*n+2≤m := by
  have on := f.one
  have p := r.pos
  have ev := r.even
  have s := r.short q
  have nq := r.near q
  have a := f.exact (Int.le_refl q) (by
    apply Int.lt_of_not_ge; intro h
    have := f.past 0 (by omega) p (by omega)
    rw [Int.add_zero] at this; omega)
  rw [a] at s nq
  have := f.past n (by omega) (by omega)
  omega

/-- Four boundaries: a chain of four with steps s, n+1-s, s and m-n-1-s. -/
theorem four (t : Tight m F G) (f : Flat m F q n) (three : 3≤n) {s : Int}
    (os : s%2=1) (lo : m-2*n-1≤s) (hi : s≤n) (gap : F (q-(m-n-1-s))<q+s) : Low F := by
  have r := t.toReach
  have big := room r f
  have ev := r.even
  have oo := f.other
  have fq := f.exact (Int.le_refl q) (by omega)
  have fs := f.exact (show q≤q+s by omega) (by omega)
  have fc := f.exact (show q≤q+n+1 by omega) (by omega)
  have start := r.before (show G q-1<G q by omega)
  have c1 := (Chain.single F q (q+s) (G q-1)).extend r (c := q+s) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have c2 := c1.extend r (c := q+n+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have c3 := c2.extend r (c := q+n+1+s) (by omega) (by omega) (by omega) (by omega) (by omega)
  have w := r.wrap (q-(m-n-1-s))
  rw [show q-(m-n-1-s)+m=q+n+1+s by omega] at w
  exact t.closed c3 (by omega) (by omega)
    (f.reach (by omega) (by omega) (by omega) (Int.le_refl _)) (by omega) (by omega) (by omega)

/-- When both choices of `four` fail, two boundaries reach all others. -/
theorem diamond (t : Tight m F G) (f : Flat m F q n) (three : 3≤n) (small : m≤3*n-1)
    (g1 : q+(m-2*n-1)≤F (q-n)) (g2 : q+(m-2*n+1)≤F (q-n+2)) : False := by
  have r := t.toReach
  have big := room r f
  have ev := r.even
  have oo := f.other
  have fq := f.exact (Int.le_refl q) (by omega)
  have fc := f.exact (show q≤q+n+1 by omega) (by omega)
  have back (z : Int) (h : q-n≤z) (h' : z<q) : F z≤z+m-n-1 := by
    have a := f.reach (u := z-n+m) (v := z+m) (by omega) (by omega) (by omega) (by omega)
    rw [show z-n+m=(z-n)+m by omega,r.wrap] at a
    have b := r.short z
    apply Int.le_of_not_gt; intro lt
    have c := r.mono (show z-n+m≤F z by omega)
    rw [r.wrap] at c
    omega
  have e1 := back (q-n) (by omega) (by omega)
  have e2 := back (q-n+2) (by omega) (by omega)
  have all := t.finite (a := q-n) (L := [q-n,q-n+2,q,q+n+1]) (by simp; omega) (by simp; omega) (by simp) (by
    have c1 : share m F G [q-n,q-n+2,q,q+n+1] (q-n)≤1 := by simp [share,alt,odd]; omega
    have c2 : share m F G [q-n,q-n+2,q,q+n+1] (q-n+2)≤ -1 := by simp [share,alt,odd]; omega
    have c3 : share m F G [q-n,q-n+2,q,q+n+1] q≤2 := by simp [share,alt,odd]; omega
    have c4 : share m F G [q-n,q-n+2,q,q+n+1] (q+n+1)≤ -2 := by simp [share,alt,odd]; omega
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  have := all (q+1) (by omega) (by omega)
  simp at this
  omega

/-- Three or more boundaries within the radius all along a period: not tight. -/
theorem sparse (t : Tight m F G) (f : Flat m F q n) (three : 3≤n) : False := by
  have r := t.toReach
  have big := room r f
  have ev := r.even
  have oo := f.other
  have fq := f.exact (Int.le_refl q) (by omega)
  have no : ¬Low F := fun h => by have := h q; omega
  have start (x : Int) := r.before (show G x-1<G x by omega)
  by_cases small : m≤3*n-1
  · by_cases g1 : F (q-n)<q+(m-2*n-1)
    · exact no (t.four f three (s := m-2*n-1) (by omega) (by omega) (by omega)
        (by rwa [show m-n-1-(m-2*n-1)=n by omega]))
    by_cases g2 : F (q-n+2)<q+(m-2*n+1)
    · exact no (t.four f three (s := m-2*n+1) (by omega) (by omega) (by omega)
        (by rwa [show q-(m-n-1-(m-2*n+1))=q-n+2 by omega]))
    exact t.diamond f three small (by omega) (by omega)
  by_cases gap : F (q-n)<q+n
  · have c1 := (Chain.single F q (q+n) (G q-1)).extend r (c := q+n) (by omega) (by omega) (by omega)
      (by have := start q; omega) (by omega)
    obtain ⟨z,T,ch,zl,zh⟩ := f.fill r (t := q-n+m) (q-n+m-(q+n)).toNat (q+n) q _ (Nat.le_refl _) c1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have fz := f.exact zl (by omega)
    have w := r.wrap (q-n)
    exact no (t.closed ch (by omega) (by omega)
      (f.reach (by omega) (by omega) (by omega) (Int.le_refl _)) (by omega) (by omega) (by omega))
  · have f1 := f.exact (show q≤q+1 by omega) (by omega)
    have f2 : F (q-2)=q+n := by
      have := r.mono (show q-n≤q-2 by omega)
      have := r.mono (show q-2≤q by omega)
      omega
    have c1 := (Chain.single F (q+1) (q+1+n) (G (q+1)-1)).extend r (c := q+1+n) (by omega) (by omega)
      (by omega) (by have := start (q+1); omega) (by omega)
    obtain ⟨z,T,ch,zl,zh⟩ := f.fill r (t := q-2-n+m) (q-2-n+m-(q+1+n)).toNat (q+1+n) (q+1) _
      (Nat.le_refl _) c1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have fz := f.exact zl (by omega)
    have fb := f.exact (show q≤q-2-n+m by omega) (by omega)
    have c2 := ch.extend r (c := q-2+m) (by omega) (by omega) (by omega) (by omega) (by omega)
    have w := r.wrap (q-2)
    exact no (t.closed c2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-- With at most one exception per period, each boundary reaches at most the next one. -/
theorem thin (t : Tight m F G) : ∃ q, ∀ i, q<i → i<q+m → F i≤i+1 := by
  by_cases no : Low F
  · exact ⟨0,fun i _ _ => no i⟩
  obtain ⟨q,n,f⟩ := t.flat no
  have oo := f.other
  by_cases three : 3≤n
  · exact (t.sparse f three).elim
  exact ⟨q-1,fun i lo hi => by have := f.exact (show q≤i by omega) (by omega); omega⟩

end Tight
end EqualRuns.Word.Cut
