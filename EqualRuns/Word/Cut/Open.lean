import EqualRuns.Word.Cut.Select

/-!
Words on the positions 0 to n-1 of a path. Among the words with fewest equal
pairs within r, keep those with most equal pairs at distance 1, then 2, and so
on. No nonempty set of boundaries of such a word can move both ways at a total
cost of zero.
-/
namespace EqualRuns.Word.Cut.Path
variable {f g p : Tape} {n r i k x : Int}

/-- Equal pairs of positions at distance k. -/
def level (f : Tape) (n k : Int) : Int := span (fun i => same (f i) (f (i+k))) 0 (n-k)
/-- Equal pairs of positions within r. -/
def kept (f : Tape) (n r : Int) : Int := span (level f n) 1 (r+1)
/-- Pairs of positions within r with different colors: the edges cut in the
r-th power of the path. -/
def cut (f : Tape) (n r : Int) : Int :=
  span (fun k => span (fun i => 1-same (f i) (f (i+k))) 0 (n-k)) 1 (r+1)

theorem cutKept (f : Tape) (rn : r≤n) (rad : 0≤r) :
    cut f n r = span (fun k => n-k) 1 (r+1) - kept f n r := by
  unfold cut kept
  rw [←Word.sub]
  refine congr (by omega) fun k _ _ => ?_
  unfold level
  rw [Word.sub,constant _ (by omega)]; omega

/-- Fewest equal pairs within r, then most equal pairs at distances 1 to k in turn. -/
abbrev Best (n r : Int) : Nat → Tape → Prop := Select (fun _ => True) (kept · n r) (fun k f => level f n k)

theorem levelCap (f : Tape) (pos : 0≤n) (k : Nat) : level f n k≤n := by
  by_cases le : k≤n
  · have := mono (f := fun i => same (f i) (f (i+k))) (g := fun _ => 1) (show 0≤n-k by omega)
      fun i _ _ => (range _ _).2
    rw [constant _ (by omega)] at this
    unfold level; omega
  · unfold level span
    rw [show (n-k-0).toNat=0 by omega]; exact pos

theorem bestExists (pos : 0≤n) (k : Nat) : ∃ f, Best n r k f :=
  Select.exist ⟨fun _ => true,trivial⟩ (fun _ => nonneg fun _ _ _ => nonneg fun _ _ _ => (range _ _).1)
    (fun k f => levelCap f pos k) k

/-- The set p consists of boundaries strictly inside the path. -/
def Inner (f p : Tape) (n : Int) := ∀ i, p i=true → 1≤i ∧ i<n ∧ splitAt f i

/-- Second difference at one distance, with the two terms at the ends of the path. -/
theorem secondPath (inn : Inner f p n) (kn : k<n) :
    level (right f p) n k + level (left f p) n k = 2*level f n k + span (term f p k) 1 (n-k)
      - bit (p k)*(sign (f 0)*sign (f k)) - bit (p (n-k))*(sign (f (n-k-1))*sign (f (n-1))) := by
  have p0 : p 0=false := by simpa using fun h => (inn 0 h).1
  have pn : p n=false := by simpa using fun h => (inn n h).2.1
  have head (g : Tape) := first (fun i => same (g i) (g (i+k))) (show 0<n-k by omega)
  have tail (g : Tape) : span (fun i => same (g i) (g (i+k))) 0 (n-k) =
      span (fun i => same (g (i-1)) (g (i-1+k))) 1 (n-k)+same (g (n-k-1)) (g (n-1)) := by
    have := shift (fun i => same (g i) (g (i+k))) 1 (n-k+1) (-1)
    rw [last _ (by omega),show n-k+1+ -1=n-k by omega,show n-k+ -1+k=n-1 by omega] at this
    exact this.symm
  have mid := congr (show 1≤n-k by omega) fun i _ _ => moves f p k i
  have ends : ∀ x y z : Bool, same x (xor y z)=same x y-bit z*(sign x*sign y) ∧
      same (xor x z) y=same x y-bit z*(sign x*sign y) := by decide
  have h1 := head (right f p); have h2 := tail (left f p); have h3 := head f; have h4 := tail f
  simp only [Int.zero_add] at h1 h3
  rw [show right f p 0=f 0 by simp [right,p0],show right f p k=xor (f k) (p k) from rfl,(ends _ _ _).1] at h1
  rw [show left f p (n-1)=f (n-1) by simp [left,pn],
    show left f p (n-k-1)=xor (f (n-k-1)) (p (n-k)) by unfold left; rw [Int.sub_add_cancel],(ends _ _ _).2] at h2
  rw [Word.add,Word.add,Word.add] at mid
  unfold level; omega

/-- k is a distance between a boundary in p and one outside, or an end. -/
def Gap (f p : Tape) (n k : Int) : Prop :=
  (0<k ∧ k<n) ∧ (p k=true ∨ p (n-k)=true ∨ ∃ i, 1≤i ∧ i+k<n ∧ Apart f p i k)

theorem plus (inn : Inner f p n) (low : ∀ m, m<k → ¬Gap f p n m) (yes : Gap f p n k) :
    2*level f n k < level (right f p) n k + level (left f p) n k := by
  obtain ⟨⟨kp,kn⟩,cases⟩ := yes
  rw [secondPath inn kn]
  have opp {i : Int} (lo : 1≤i) (hi : i+k<n) (yes : Apart f p i k) : term f p k i=2 :=
    opposite yes (closest (fun j m a b c d no => low m d ⟨⟨c,by omega⟩,Or.inr (Or.inr ⟨j,by omega,by omega,no⟩)⟩) kp yes)
  have all (i : Int) (lo : 1≤i) (hi : i<n-k) : 0≤term f p k i := by
    by_cases yes : Apart f p i k
    · rw [opp lo (by omega) yes]; decide
    · rw [idle (fun i h => (inn i h).2.2) yes]; decide
  have start (h : p k=true) : sign (f 0)*sign (f k) = -1 := by
    have sk := (inn _ h).2.2
    have e : f (k-1)=f 0 := piece (by omega) fun j lo hi cut => by
      by_cases q : p j=true
      · exact low j (by omega) ⟨⟨by omega,by omega⟩,Or.inl q⟩
      · exact low (k-j) (by omega) ⟨⟨by omega,by omega⟩,Or.inr (Or.inr ⟨j,by omega,by omega,cut,
          by rwa [show j+(k-j)=k by omega],by rw [show j+(k-j)=k by omega,h]; exact q⟩)⟩
    rw [← e,split sk,Int.neg_mul,square]
  have stop (h : p (n-k)=true) : sign (f (n-k-1))*sign (f (n-1)) = -1 := by
    have sk := (inn _ h).2.2
    have e : f (n-1)=f (n-k) := piece (by omega) fun j lo hi cut => by
      by_cases q : p j=true
      · exact low (n-j) (by omega) ⟨⟨by omega,by omega⟩,Or.inr (Or.inl (by rwa [show n-(n-j)=j by omega]))⟩
      · exact low (j-(n-k)) (by omega) ⟨⟨by omega,by omega⟩,Or.inr (Or.inr ⟨n-k,by omega,by omega,sk,
          by rwa [show n-k+(j-(n-k))=j by omega],by rw [show n-k+(j-(n-k))=j by omega,h]; exact fun e => q e.symm⟩)⟩
    rw [e,split sk,Int.neg_mul,square]
  have ends (x : Bool) {v : Int} (h : x=true → v = -1) : 0≤ -(bit x*v) ∧ (x=true → 1≤ -(bit x*v)) := by
    cases x
    · simp [bit]
    · rw [h rfl]; decide
  have s1 := ends _ start; have s2 := ends _ stop
  have sum := nonneg all
  rcases cases with h | h | ⟨i,lo,hi,yes⟩
  · have := s1.2 h; omega
  · have := s2.2 h; omega
  · have := single all lo (show i<n-k by omega); rw [opp lo hi yes] at this; omega

theorem stuckPath {top : Nat} (large : n≤top) (best : Best n r top f) (inn : Inner f p n)
    (some : ∃ i, p i=true) :
    2*kept f n r < kept (right f p) n r + kept (left f p) n r := by
  apply Int.lt_of_not_ge; intro le
  obtain ⟨k,yes,low⟩ := least (p := Gap f p n) (u := 0)
    (some.imp fun i h => ⟨by have := inn i h; omega,Or.inl h⟩) fun _ h => Int.le_of_lt h.1.1
  have low (m : Int) (lt : m<k) (no : Gap f p n m) : False := by have := low m no; omega
  have kp := yes.1
  have := (best.less (show k.toNat≤top by omega)).pair (g := right f p) (h := left f p) trivial trivial le
    (fun m lo hi => by
      have no (h) := low m (by omega) ⟨⟨by omega,by omega⟩,h⟩
      rw [secondPath inn (by omega),vanish _ (by omega) fun i l h => idle (fun i h => (inn i h).2.2)
        fun w => no (Or.inr (Or.inr ⟨i,l,by omega,w⟩)),show p m=false by simpa using fun h => no (Or.inl h),
        show p (n-m)=false by simpa using fun h => no (Or.inr (Or.inl h))]
      simp [bit]) (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at this
  have := plus inn low yes
  omega

end EqualRuns.Word.Cut.Path
