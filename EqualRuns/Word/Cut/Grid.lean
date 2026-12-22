import EqualRuns.Word.Cut.Shift

/-!
Boundaries of a cyclic word, by index. F i is the last boundary within the
radius after boundary i, and G i the first one within the radius before it.
`Tight` says that no proper set of boundaries can move at no cost.
-/
namespace EqualRuns.Word.Cut

def odd (i : Int) : Int := i%2
/-- Equal colors count 1 and opposite colors count -1. -/
def alt (i : Int) : Int := 1-2*(i%2)

theorem altStep (i : Int) : alt (i+1)=-alt i := by unfold alt; omega
theorem altSub (i j : Int) : alt i*alt j=alt (i-j) := by
  unfold alt
  rcases Int.emod_two_eq i with a | a <;> rcases Int.emod_two_eq j with b | b <;> rw [a,b] <;> omega
theorem altSquare (i : Int) : alt i*alt i=1 := by rw [altSub,Int.sub_self]; rfl
theorem signEven (i : Int) : sign (decide (i%2=0))=alt i := by
  unfold sign alt; simp only [decide_eq_true_eq]; split <;> omega

/-- Cost of boundary i in the set s, up to a factor 2. -/
def weigh (F G : Int → Int) (s : Int → Bool) (i : Int) : Int :=
  bit (s i)*(odd (F i-i)+odd (i-G i)+2*span (fun j => bit (s j)*alt (j-i)) (i+1) (F i+1))

structure Reach (m : Int) (F G : Int → Int) : Prop where
  pos : 0<m
  even : m%2=0
  self : ∀ i, i ≤ F i
  link : ∀ i j, j ≤ F i ↔ G j ≤ i
  wrap : ∀ i, F (i+m) = F i+m
  short : ∀ i, F (F i) < i+m

structure Tight (m : Int) (F G : Int → Int) : Prop extends Reach m F G where
  cost : ∀ s : Int → Bool, Period m s → (∃ i, s i = true) → (∃ i, s i = false) →
    ∀ a, 0 < span (weigh F G s) a (a+m)

variable {m n q a b c d i j u v w x y z e h : Int} {F G : Int → Int} {T : Int → Prop}

theorem spike (v : Int) (lo : a≤w) (hi : w<b) :
    span (fun i => if i=w then v else 0) a b = v := by
  rw [oneTerm _ lo hi fun i _ _ ne => ite_eq_right ne]
  exact ite_eq_left rfl

namespace Reach

theorem mono (r : Reach m F G) (le : i≤j) : F i ≤ F j :=
  (r.link j (F i)).2 (Int.le_trans ((r.link i (F i)).1 (Int.le_refl _)) le)

theorem near (r : Reach m F G) (i : Int) : F i < i+m :=
  Int.lt_of_le_of_lt (r.self _) (r.short i)

theorem back (r : Reach m F G) (i : Int) : i ≤ F (G i) := (r.link _ _).2 (Int.le_refl _)
theorem before (r : Reach m F G) (h : i < G j) : F i < j := by
  apply Int.lt_of_not_ge; intro le
  have := (r.link i j).1 le
  omega

/-- The first boundary that reaches j, from the boundary just before it. -/
theorem first (r : Reach m F G) (no : F (i-1) < j) (yes : j ≤ F i) : G j = i := by
  have a := (r.link i j).1 yes
  apply Int.le_antisymm a
  apply Int.le_of_not_gt; intro lt
  have := r.mono (show G j ≤ i-1 by omega)
  have := r.back j
  omega

theorem wrapG (r : Reach m F G) (i : Int) : G (i+m) = G i+m := by
  apply Int.le_antisymm
  · rw [←r.link,r.wrap]; have := r.back i; omega
  · have : G i ≤ G (i+m)-m := by
      rw [←r.link]
      have a := r.back (i+m)
      have b := r.wrap (G (i+m)-m)
      rw [Int.sub_add_cancel] at b
      omega
    omega

theorem wraps (r : Reach m F G) (i c : Int) : F (i+c*m) = F i+c*m := Word.wraps r.wrap i c

end Reach

/-- Boundary i with an even number of boundaries within the radius after it. -/
def Ahead (F : Int → Int) (i : Int) := (F i-i)%2=0
/-- Boundary i with an even number of boundaries within the radius before it. -/
def Behind (G : Int → Int) (i : Int) := (i-G i)%2=0

/-- Repeat a set given on the indices from a to a+m-1. -/
noncomputable def spread (T : Int → Prop) (a m i : Int) : Bool :=
  @decide (T (a+(i-a)%m)) (Classical.propDecidable _)

theorem spreadHere (lo : a≤i) (hi : i<a+m) : spread T a m i = true ↔ T i := by
  unfold spread
  rw [Int.emod_eq_of_lt (by omega) (by omega),show a+(i-a)=i by omega]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem spreadNext (lo : a+m≤i) (hi : i<a+m+m) : spread T a m i = true ↔ T (i-m) := by
  unfold spread
  rw [show i-a=(i-m-a)+1*m by omega,Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (by omega) (by omega),show a+(i-m-a)=i-m by omega]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem spreadPeriod (T : Int → Prop) (a m : Int) : Period m (spread T a m) := by
  intro i
  unfold spread
  rw [show i+m-a=i-a+1*m by omega,Int.add_mul_emod_self_right]

theorem unmark {s : Int → Bool} (h : ¬ s i = true) (v : Int) : bit (s i)*v = 0 := by
  have : s i = false := by simpa using h
  rw [this]; simp [bit]

theorem hold {s : Int → Bool} (h : s i = true) (v : Int) : bit (s i)*v = v := by
  rw [h]; simp [bit]

theorem oddLe (i : Int) : odd i ≤ 1 := by unfold odd; omega

/-- The members of a repeated finite set in a window of at most two periods. -/
theorem tally {L : List Int} (nd : L.Nodup) (inL : ∀ x, x∈L → a≤x ∧ x<a+m) (au : a≤u) (uv : u≤v)
    (va : v≤a+m+m) (g : Int → Int) : span (fun j => bit (spread (·∈L) a m j)*g j) u v =
      (L.map fun x => (if u≤x ∧ x<v then g x else 0)+(if u≤x+m ∧ x+m<v then g (x+m) else 0)).sum := by
  have spikeIf (x w : Int) : (if u≤x ∧ x<v then w else 0) = span (fun i => if i=x then w else 0) u v := by
    by_cases h : u≤x ∧ x<v
    · rw [ite_eq_left h,spike _ h.1 h.2]
    · rw [ite_eq_right h,vanish _ uv fun i _ _ => ite_eq_right (by omega)]
  induction L with
  | nil => exact vanish _ uv fun j _ _ => by simp [spread,bit]
  | cons x L ih =>
    have nd := List.nodup_cons.1 nd
    have ix := inL x (List.mem_cons_self ..)
    rw [List.map_cons,List.sum_cons,← ih nd.2 fun y h => inL y (List.mem_cons_of_mem _ h),
      spikeIf,spikeIf,← Word.add,← Word.add]
    refine congr uv fun j lo hi => ?_
    obtain ⟨z,jz,on⟩ : ∃ z, (a≤z ∧ z<a+m ∧ (j=z ∨ j=z+m)) ∧ ∀ T, spread T a m j=true ↔ T z := by
      by_cases near : j<a+m
      · exact ⟨j,by omega,fun T => spreadHere (by omega) near⟩
      · exact ⟨j-m,by omega,fun T => spreadNext (by omega) (by omega)⟩
    by_cases e : z=x
    · subst e
      simp only [bit]; grind
    · have : spread (·∈x::L) a m j=spread (·∈L) a m j := by rw [Bool.eq_iff_iff,on,on]; simp [e]
      rw [this,ite_eq_right (by omega),ite_eq_right (by omega)]; omega

/-- The share of i in the cost of the finite set L, repeated with period m. -/
def share (m : Int) (F G : Int → Int) (L : List Int) (i : Int) : Int :=
  odd (F i-i)+odd (i-G i)+2*(L.map fun x => (if i<x ∧ x≤F i then alt (x-i) else 0)+
    (if i<x+m ∧ x+m≤F i then alt (x+m-i) else 0)).sum

namespace Tight

/-- Finitely many boundaries of one period whose costs sum to at most zero are all of them. -/
theorem finite (t : Tight m F G) {L : List Int} (nd : L.Nodup) (inL : ∀ x, x∈L → a≤x ∧ x<a+m) (ne : L≠[])
    (sum : (L.map (share m F G L)).sum≤0) : ∀ i, a≤i → i<a+m → i∈L := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  have r := t.toReach; have mp := r.pos
  intro i lo hi
  apply Classical.byContradiction; intro no
  have pos := t.cost (spread (·∈L) a m) (spreadPeriod _ a m) ⟨x,(spreadHere (inL x hx).1 (inL x hx).2).2 hx⟩
    ⟨i,by simpa using fun e => no ((spreadHere lo hi).1 e)⟩ a
  unfold weigh at pos
  rw [tally nd inL (Int.le_refl a) (by omega) (by omega)] at pos
  have : (L.map fun x => (if a≤x ∧ x<a+m then odd (F x-x)+odd (x-G x)+
      2*span (fun j => bit (spread (·∈L) a m j)*alt (j-x)) (x+1) (F x+1) else 0)+
      (if a≤x+m ∧ x+m<a+m then odd (F (x+m)-(x+m))+odd (x+m-G (x+m))+
      2*span (fun j => bit (spread (·∈L) a m j)*alt (j-(x+m))) (x+m+1) (F (x+m)+1) else 0)) = L.map (share m F G L) := by
    refine List.map_congr_left fun x hx => ?_
    have ix := inL x hx; have := r.self x; have := r.near x
    rw [ite_eq_left ix,ite_eq_right (by omega),tally nd inL (by omega) (by omega) (by omega)]
    unfold share
    simp only [Int.add_zero,Int.add_one_le_iff,Int.lt_add_one_iff]
  rw [this] at pos; omega

/-- A set given over one period whose costs sum to at most zero is everything. -/
theorem full (t : Tight m F G) (T : Int → Prop) (a : Int) (c : Int → Int)
    (some : ∃ i, a≤i ∧ i<a+m ∧ T i)
    (cost : ∀ i, a≤i → i<a+m → T i →
      odd (F i-i)+odd (i-G i)+2*span (fun j => bit (spread T a m j)*alt (j-i)) (i+1) (F i+1) ≤ c i)
    (zero : ∀ i, a≤i → i<a+m → ¬T i → 0≤c i)
    (sum : span c a (a+m) ≤ 0) : ∀ i, a≤i → i<a+m → T i := by
  intro j lo hi
  apply Classical.byContradiction; intro no
  obtain ⟨i,l,h,yes⟩ := some
  have s := t.cost (spread T a m) (spreadPeriod T a m) ⟨i,(spreadHere l h).2 yes⟩
    ⟨j,by simpa using fun e => no ((spreadHere lo hi).1 e)⟩ a
  have le := Word.mono (f := weigh F G (spread T a m)) (g := c) (show a≤a+m by omega) (by
    intro i l h
    unfold weigh
    by_cases y : T i
    · rw [hold ((spreadHere l h).2 y)]; exact cost i l h y
    · rw [unmark (fun e => y ((spreadHere l h).1 e))]; exact zero i l h y)
  omega

end Tight

/-- A chain from a to b: each element reaches exactly the next one, of
the other color. The last element before b is at most z, and the second
element is at least e. -/
structure Chain (F : Int → Int) (a e z b : Int) (T : Int → Prop) : Prop where
  start : T a
  inside : ∀ u, T u → a≤u ∧ u≤b
  before : ∀ u, T u → u<b → u≤z
  after : ∀ u, T u → u=a ∨ e≤u
  step : ∀ u, T u → u<b → ∃ w, T w ∧ u<w ∧ w≤F u ∧ (w-u)%2=1 ∧
    ∀ w', T w' → u<w' → w'≤F u → w'=w

theorem Chain.single (F : Int → Int) (a e z : Int) : Chain F a e z a (fun u => u=a) where
  start := rfl
  inside := fun u h => by omega
  before := fun u h _ => by omega
  after := fun u h => Or.inl h
  step := fun u h _ => by omega

theorem Chain.extend (r : Reach m F G) (k : Chain F a e z b T) (lt : b<c) (hit : c≤F b)
    (other : (c-b)%2=1) (skip : F z<c) (second : e≤c) :
    Chain F a e b c (fun u => T u ∨ u=c) where
  start := Or.inl k.start
  inside := by
    have := (k.inside _ k.start).2
    rintro u (h|h)
    · have := k.inside u h; omega
    · omega
  before := by
    rintro u (h|h) _
    · exact (k.inside u h).2
    · omega
  after := by
    rintro u (h|h)
    · exact k.after u h
    · right; omega
  step := by
    rintro u (h|h) l
    · by_cases eq : u=b
      · subst u
        refine ⟨c,Or.inr rfl,lt,hit,other,?_⟩
        rintro w' (h'|h') l' _
        · have := (k.inside w' h').2; omega
        · exact h'
      · have ub := (k.inside u h).2
        obtain ⟨w,tw,l1,l2,l3,l4⟩ := k.step u h (by omega)
        refine ⟨w,Or.inl tw,l1,l2,l3,?_⟩
        rintro w' (h'|h') l' r'
        · exact l4 w' h' l' r'
        · have := r.mono (k.before u h (by omega)); omega
    · omega

namespace Tight

/-- A run of steps with one unknown element after each: every boundary then
reaches at most the next one. -/
def Low (F : Int → Int) := ∀ i, F i ≤ i+1

theorem lower (r : Reach m F G) (a : Int) (h : ∀ i, a≤i → i<a+m → F i ≤ i+1) : Low F :=
  everywhere r.pos (fun i => by rw [r.wrap]; omega) h

/-- Sum over the forward window of a chain element that is not the last one. -/
theorem stepSum (k : Chain F a e z b T) (cap : F u<a+m) (h : T u) (lt : u<b) :
    span (fun j => bit (spread T a m j)*alt (j-u)) (u+1) (F u+1) = -1 := by
  obtain ⟨w,tw,l1,l2,l3,l4⟩ := k.step u h lt
  have lo := (k.inside u h).1
  rw [oneTerm _ (show u+1≤w by omega) (by omega)]
  · rw [hold ((spreadHere (by omega) (by omega)).2 tw)]; unfold alt; omega
  · intro i l h' ne
    apply unmark; intro yes
    exact ne (l4 i ((spreadHere (by omega) (by omega)).1 yes) (by omega) (by omega))

/-- Open chain with an even mark at both ends. -/
theorem opened (t : Tight m F G) (k : Chain F a e z b T) (lt : a<b) (cap : F b<a+m)
    (left : Ahead F a ∨ Behind G a) (right : Ahead F b ∨ Behind G b) : Low F := by
  have r := t.toReach
  have reach (u : Int) (h : T u) : F u<a+m := by
    have := r.mono (k.inside u h).2; omega
  have sb := r.self b
  have bound (u : Int) : odd (F u-u)+odd (u-G u) ≤ 2 := by
    have := oddLe (F u-u); have := oddLe (u-G u); omega
  have less (u : Int) (h : Ahead F u ∨ Behind G u) : odd (F u-u)+odd (u-G u) ≤ 1 := by
    unfold Ahead Behind at h; unfold odd at *; omega
  have all := t.full T a (fun i => (if i=a then -1 else 0)+(if i=b then 1 else 0))
    ⟨a,Int.le_refl _,by omega,k.start⟩ (by
      intro i lo hi h
      by_cases eq : i=b
      · subst i
        have none : span (fun j => bit (spread T a m j)*alt (j-b)) (b+1) (F b+1) = 0 := by
          apply vanish _ (by omega)
          intro j l h'
          apply unmark; intro yes
          have := (k.inside j ((spreadHere (by omega) (by omega)).1 yes)).2
          omega
        have := less b right
        omega
      · have ub := (k.inside i h).2
        rw [stepSum k (reach i h) h (by omega),ite_eq_right eq]
        by_cases eq' : i=a
        · subst i; have := less a left; omega
        · have := bound i; omega)
    (by
      intro i lo hi h
      have na : i≠a := fun e => h (e ▸ k.start)
      split <;> omega)
    (by rw [Word.add,spike _ (Int.le_refl a) (by omega),spike _ (by omega : a≤b) (by omega)]; omega)
  apply lower r a
  intro i lo hi
  have ti := all i lo hi
  apply Int.le_of_not_gt; intro gt
  have := reach i ti
  have ub := (k.inside _ (all (i+2) (by omega) (by omega))).2
  obtain ⟨w,_,_,_,_,only⟩ := k.step i ti (by omega)
  have a2 := only (i+2) (all _ (by omega) (by omega)) (by omega) (by omega)
  omega

/-- One boundary with even marks on both sides. -/
theorem lone (t : Tight m F G) (h1 : Ahead F a) (h2 : Behind G a) : False := by
  have r := t.toReach
  have near := r.near a; have self := r.self a; have ev := r.even
  unfold Ahead at h1; unfold Behind at h2
  have all := t.finite (a := a) (L := [a]) (by simp) (by simp; omega) (by simp) (by simp [share,odd]; omega)
  have := all (a+1) (by omega) (by omega)
  simp at this; omega

/-- Closed chain around the cycle. -/
theorem closed (t : Tight m F G) (k : Chain F a e z b T) (lt : a<b) (cap : b<a+m)
    (hit : a+m≤F b) (other : (a+m-b)%2=1) (skip : F z<a+m) (tail : F b<e+m) : Low F := by
  have r := t.toReach
  have reach (u : Int) (h : T u) (lt : u<b) : F u<a+m := by
    have := r.mono (k.before u h lt); omega
  have bound (u : Int) : odd (F u-u)+odd (u-G u) ≤ 2 := by
    have := oddLe (F u-u); have := oddLe (u-G u); omega
  have nb := r.near b
  have final : span (fun j => bit (spread T a m j)*alt (j-b)) (b+1) (F b+1) = -1 := by
    rw [oneTerm _ (show b+1≤a+m by omega) (by omega)]
    · rw [hold ((spreadNext (by omega) (by omega)).2 (by rw [Int.add_sub_cancel]; exact k.start))]
      unfold alt; omega
    · intro i l h' ne
      apply unmark; intro yes
      by_cases small : i<a+m
      · have := (k.inside i ((spreadHere (by omega) small).1 yes)).2; omega
      · have := k.after _ ((spreadNext (by omega) (by omega)).1 yes); omega
  have all := t.full T a (fun _ => 0) ⟨a,Int.le_refl _,by omega,k.start⟩ (by
      intro i lo hi h
      have := bound i
      by_cases eq : i=b
      · subst i; omega
      · have ub := (k.inside i h).2
        rw [stepSum k (reach i h (by omega)) h (by omega)]; omega)
    (fun _ _ _ _ => Int.le_refl _) (by rw [zeros]; omega)
  apply lower r a
  intro i lo hi
  have ti := all i lo hi
  apply Int.le_of_not_gt; intro gt
  by_cases eq : i=b
  · subst i
    have := (k.inside _ (all (a+m-1) (by omega) (by omega))).2
    have := k.after _ (all (a+1) (by omega) (by omega))
    omega
  have ub := (k.inside i ti).2
  have := reach i ti (by omega)
  obtain ⟨w,_,_,_,_,only⟩ := k.step i ti (by omega)
  have a2 := only (i+2) (all _ (by omega) (by omega)) (by omega) (by omega)
  omega

end Tight
end EqualRuns.Word.Cut
