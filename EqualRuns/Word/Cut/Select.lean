import EqualRuns.Word.Cut.Shift

/-!
Among the words with fewest equal pairs within r, keep those with most equal
pairs at distance 1, then at distance 2, and so on. No proper set of
boundaries of such a word can move both ways at a total cost of zero.
-/
namespace EqualRuns.Word.Cut
section
variable {ok : Tape → Prop} {total : Tape → Int} {lag : Nat → Tape → Int} {f g h : Tape} {k m : Nat}

/-- Among the words that satisfy ok, those with the least total, among these
the ones with the largest lag 1, then the largest lag 2, and so on up to k. -/
def Select (ok : Tape → Prop) (total : Tape → Int) (lag : Nat → Tape → Int) : Nat → Tape → Prop
  | 0, f => ok f ∧ ∀ g, ok g → total f ≤ total g
  | k+1, f => Select ok total lag k f ∧ ∀ g, Select ok total lag k g → lag (k+1) g ≤ lag (k+1) f

namespace Select

theorem less (best : Select ok total lag k f) (le : m ≤ k) : Select ok total lag m f := by
  induction le with
  | refl => exact best
  | step _ ih => exact ih best.1

theorem start (best : Select ok total lag k f) : ok f ∧ ∀ g, ok g → total f ≤ total g :=
  best.less (Nat.zero_le k)

theorem exist {u : Int} (some : ∃ f, ok f) (low : ∀ f, 0 ≤ total f) (high : ∀ k f, lag k f ≤ u) (k : Nat) :
    ∃ f, Select ok total lag k f := by
  induction k with
  | zero =>
    obtain ⟨_,⟨f,yes,rfl⟩,low⟩ := least (p := fun t => ∃ f, ok f ∧ t = total f) (u := 0)
      (some.elim fun f h => ⟨_,f,h,rfl⟩) (by rintro _ ⟨f,_,rfl⟩; exact low f)
    exact ⟨f,yes,fun g h => low _ ⟨g,h,rfl⟩⟩
  | succ k ih =>
    obtain ⟨f,yes⟩ := ih
    obtain ⟨_,⟨g,good,rfl⟩,top⟩ := maximum (p := fun t => ∃ f, Select ok total lag k f ∧ t = lag (k+1) f)
      ⟨_,f,yes,rfl⟩ (by rintro _ ⟨f,_,rfl⟩; exact high _ f)
    exact ⟨g,good,fun h yes => top _ ⟨h,yes,rfl⟩⟩

/-- If g and h together have at most twice the total of f and twice its lags
below k, then they have at most twice its lag k. -/
theorem pair (best : Select ok total lag k f) (og : ok g) (oh : ok h)
    (sum : total g+total h ≤ 2*total f) (same : ∀ m, 0 < m → m < k → lag m g+lag m h = 2*lag m f)
    (pos : 0 < k) : lag k g+lag k h ≤ 2*lag k f := by
  have both : ∀ m, m < k → Select ok total lag m g ∧ Select ok total lag m h := by
    intro m
    induction m with
    | zero =>
      intro _
      have a := best.start.2 g og; have b := best.start.2 h oh
      exact ⟨⟨og,fun x ox => by have := best.start.2 x ox; omega⟩,⟨oh,fun x ox => by have := best.start.2 x ox; omega⟩⟩
    | succ m ih =>
      intro lt
      obtain ⟨x,y⟩ := ih (by omega)
      have top := (best.less (Nat.le_of_lt lt)).2
      have := top _ x; have := top _ y; have := same (m+1) (by omega) lt
      exact ⟨⟨x,fun u ou => by have := top u ou; omega⟩,⟨y,fun u ou => by have := top u ou; omega⟩⟩
  obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  obtain ⟨x,y⟩ := both k (by omega)
  have := best.2 _ x; have := best.2 _ y
  omega

end Select
end

variable {f g p : Tape} {n r : Int}

/-- Fewest equal pairs within r, then most equal pairs at distances 1 to k in turn. -/
abbrev Pick (n r : Int) : Nat → Tape → Prop := Select (Period n) (pairs · n r) (fun k f => lag f n k)

theorem lagBound (f : Tape) (pos : 0<n) (k : Int) : lag f n k≤n := by
  have := mono (f := fun i => same (f i) (f (i+k))) (g := fun _ => 1) (Int.le_of_lt pos)
    fun i _ _ => (range _ _).2
  rwa [constant _ (by omega),Int.mul_one,Int.sub_zero] at this

theorem pick (pos : 0<n) (k : Nat) : ∃ f, Pick n r k f :=
  Select.exist ⟨fun _ => true,fun _ => rfl⟩ (fun _ => nonneg fun _ _ _ => nonneg fun _ _ _ => (range _ _).1)
    (fun k f => lagBound f pos k) k

/-- The closest boundaries that p separates have opposite colors: between two
boundaries of one color there is a third, and it is separated from one of them. -/
theorem closest {i k : Int} (near : ∀ j m, i≤j → j+m≤i+k → 0<m → m<k → ¬Apart f p j m) (kpos : 0<k)
    (yes : Apart f p i k) : f i≠f (i+k) := by
  intro eq
  obtain ⟨a,b,c⟩ := yes
  refine b ((piece (show i≤i+k-1 by omega) fun j lo hi cut => ?_).trans eq)
  by_cases side : p i=p j
  · exact near j (i+k-j) (by omega) (by omega) (by omega) (by omega)
      ⟨cut,by rwa [show j+(i+k-j)=i+k by omega],by rwa [show j+(i+k-j)=i+k by omega,← side]⟩
  · exact near i (j-i) (by omega) (by omega) (by omega) (by omega)
      ⟨a,by rwa [show i+(j-i)=j by omega],by rwa [show i+(j-i)=j by omega]⟩

/-- The conclusion used in every case below. -/
theorem stuck (pos : 0<n) (rad : 0≤r) {top : Nat} (large : n≤top) (best : Pick n r top f)
    (perP : Period n p) (cuts : Cuts f p)
    (some : ∃ i, p i=true) (rest : ∃ i, splitAt f i ∧ p i=false)
    (cost : span (load f p r) 0 n≤0) : False := by
  have per := best.start.1
  have sep : ∃ k, (0<k ∧ k<n) ∧ ∃ i, Apart f p i k := by
    obtain ⟨i,hi⟩ := some
    obtain ⟨j,cut,hj⟩ := rest
    apply Classical.byContradiction; intro no
    have := everywhere (a := i) pos (P := fun j => splitAt f j → p j=true)
      (fun j => by unfold splitAt; rw [show j+n-1=j-1+n by omega,per,per,perP]) (fun j lo hi' cut => ?_) j cut
    · rw [hj] at this; cases this
    · by_cases e : j=i
      · rw [e,hi]
      · exact Classical.byContradiction fun q => no ⟨j-i,⟨by omega,by omega⟩,i,cuts i hi,
          by rwa [show i+(j-i)=j by omega],by rw [show i+(j-i)=j by omega,hi]; exact fun e => q e.symm⟩
  -- the closest separated pair
  obtain ⟨k,⟨⟨kpos,small⟩,i,yes⟩,low⟩ := least (u := 0) sep fun _ h => Int.le_of_lt h.1.1
  have near (m : Int) (lo : 0<m) (hi : m<k) (i : Int) : ¬Apart f p i m := fun no => by
    have := low m ⟨⟨lo,by omega⟩,i,no⟩; omega
  have all (i : Int) : 0≤term f p k i := by
    by_cases yes : Apart f p i k
    · rw [opposite yes (closest (fun j m _ _ lo hi => near m lo hi j) kpos yes)]; decide
    · rw [idle cuts yes]; decide
  have perT : Period n (term f p k) := by
    intro i
    unfold term
    rw [show i+n+k=i+k+n by omega,show i+n-1=i-1+n by omega,show i+k+n-1=i+k-1+n by omega]
    simp only [per _,perP _]
  have grow := single (fun i _ _ => all i) (Int.le_refl i) (show i<i+n by omega)
  rw [cycle pos perT,opposite yes (closest (fun j m _ _ lo hi => near m lo hi j) kpos yes)] at grow
  have := (best.less (show k.toNat≤top by omega)).pair (rightPeriod per perP) (leftPeriod per perP)
    (by have := total per perP cuts pos rad; omega) (fun m lo hi => by
      rw [second per perP pos,vanish _ (Int.le_of_lt pos) fun i _ _ => idle cuts (near m (by omega) (by omega) i)]
      omega) (by omega)
  rw [Int.toNat_of_nonneg (by omega),second per perP pos] at this
  omega

end EqualRuns.Word.Cut
