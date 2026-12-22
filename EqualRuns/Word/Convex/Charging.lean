import EqualRuns.Word.Pairs

/-!
Lemma 2 of the paper. Fix ℓ. For every v with ℓ ≤ v < r and b_i < k_v, position
i charges 1/k_v to the (v-ℓ+1)-th position with the other bit, counting back
from i. Then only positions with b ≥ ℓ are charged, and none is charged more
than 1. All charges are multiplied by a common denominator D.
-/
namespace EqualRuns.Word.Convex
variable {f : Tape} {r n ℓ D i t : Int} {p : Int → Int → Int}

/-- What the proof needs of the charge p b v that a position with b matches
pays for the value v. The paper's charge is D/k_v if b < k_v, and 0 otherwise. -/
structure Fair (p : Int → Int → Int) (r D : Int) : Prop where
  nonneg : ∀ b v, 0 ≤ p b v
  near : ∀ b v, p b v ≠ 0 → b+v < r
  cap : ∀ b v, p b v ≠ 0 → (b+1)*p b v ≤ D
  rise : ∀ a b u v, p b v ≠ 0 → u ≤ v → p a u ≤ p b v

/-- The number of positions with the bit of t between t and i. -/
def between (f : Tape) (t i : Int) : Int := span (fun j => same (f t) (f j)) (t+1) i

/-- What position i charges to an earlier position t. If t has the other bit
and v-ℓ positions with its bit lie between t and i, then i charges t for the
value v. -/
def charge (f : Tape) (r ℓ : Int) (p : Int → Int → Int) (i t : Int) : Int :=
  if f i = !(f t) then p (behind f r i) (ℓ+between f t i) else 0

/-- The number of positions with the other bit among the r positions before i. -/
theorem others (f : Tape) (rad : 0 ≤ r) (i : Int) :
    span (fun j => same (!(f i)) (f j)) (i-r) i = r-behind f r i := by
  simp only [other]
  rw [sub,constant _ (by omega)]; unfold behind; omega

/-- What position i charges in all. -/
theorem sent (c : Fair p r D) (rad : 0 ≤ r) (l0 : 0 ≤ ℓ) (lr : ℓ ≤ r) (i : Int) :
    span (charge f r ℓ p i) (i-r) i = span (p (behind f r i)) ℓ r := by
  have all := descend (a := i-r) (b := i) (P := fun x => span (charge f r ℓ p i) x i =
    span (p (behind f r i)) ℓ (ℓ+span (fun j => same (!(f i)) (f j)) x i)) (by omega)
    (by rw [nil,nil,Int.add_zero,nil]) fun x _ hx ih => by
      have := nonneg (a := x) (b := i) fun j _ _ => (range (!(f i)) (f j)).1
      rw [first _ (show x-1 < i by omega),first (fun j => same (!(f i)) (f j)) (show x-1 < i by omega),
        Int.sub_add_cancel,ih]
      by_cases e : f i = !(f (x-1))
      · unfold charge between
        rw [ite_eq_left e,Int.sub_add_cancel,e,Bool.not_not,self,← Int.add_assoc,Int.add_right_comm,
          last _ (by rw [e,Bool.not_not] at this; omega)]
        exact Int.add_comm _ _
      · unfold charge
        rw [ite_eq_right e,show same (!(f i)) (f (x-1)) = 0 from ite_eq_right fun h => e (by rw [← h,Bool.not_not])]
        simp only [Int.zero_add]
  have no (v : Int) (h : r-behind f r i ≤ v) : p (behind f r i) v = 0 :=
    Classical.byContradiction fun some => by have := c.near _ _ some; omega
  have := behindRange f rad i
  have cut (x : Int) (h : ℓ ≤ x) (h' : r-behind f r i ≤ x) :
      span (p (behind f r i)) ℓ x = span (p (behind f r i)) ℓ (max ℓ (r-behind f r i)) := by
    rw [join _ (show ℓ ≤ max ℓ (r-behind f r i) by omega) (by omega),
      vanish _ (show _ ≤ x by omega) fun v _ _ => no v (by omega),Int.add_zero]
  rw [all,others f rad,cut _ (by omega) (by omega),cut r lr (by omega)]

/-- A position that charges t has the other bit. -/
theorem charged (some : charge f r ℓ p i t ≠ 0) :
    f i = !(f t) ∧ charge f r ℓ p i t = p (behind f r i) (ℓ+between f t i) :=
  if e : f i = !(f t) then ⟨e,ite_eq_left e⟩ else absurd (ite_eq_right e) some

/-- Only positions with b ≥ ℓ are charged. -/
theorem large (c : Fair p r D) (lo : t < i) (hi : i ≤ t+r) (some : charge f r ℓ p i t ≠ 0) :
    ℓ ≤ behind f r t := by
  obtain ⟨e,eq⟩ := charged some
  have near := c.near _ _ (eq ▸ some)
  have all := others f (show 0 ≤ r by omega) i
  have := nonneg (a := t-r) (b := i-r) fun j _ _ => (range (f t) (f j)).1
  rw [e,Bool.not_not,join _ (show i-r ≤ t by omega) (by omega),first _ lo,self] at all
  unfold behind between at *
  rw [join _ (show t-r ≤ i-r by omega) (by omega)]
  omega

/-- No position is charged more than D. The last charge to t is its largest,
and the position it comes from sees all the others. -/
theorem received (c : Fair p r D) (rad : 0 ≤ r) (D0 : 0 ≤ D) (t : Int) :
    span (fun i => charge f r ℓ p i t) (t+1) (t+r+1) ≤ D := by
  refine climb (a := t+1) (P := fun y => span (fun i => charge f r ℓ p i t) (t+1) y ≤ D) (by omega) (by rwa [nil])
    fun y lo hi ih => ?_
  rw [last _ lo]
  by_cases some : charge f r ℓ p y t = 0
  · omega
  obtain ⟨e,eq⟩ := charged some
  rw [eq] at some ⊢
  have pays := c.nonneg (behind f r y) (ℓ+between f t y)
  have cap := c.cap _ _ some
  -- the earlier charges are at most this one, and come from positions that y sees
  have old := mono (g := fun i => p (behind f r y) (ℓ+between f t y)*same (f y) (f i)) lo fun i a b =>
    show charge f r ℓ p i t ≤ _ by
      by_cases h : charge f r ℓ p i t = 0
      · rw [h]; exact Int.mul_nonneg pays (range _ _).1
      · obtain ⟨e',eq'⟩ := charged h
        have := nonneg (a := i) (b := y) fun j _ _ => (range (f t) (f j)).1
        rw [eq',e,e',self,Int.mul_one]
        exact c.rise _ _ _ _ some (by unfold between; rw [join _ a (Int.le_of_lt b)]; omega)
  have sees : behind f r y = _ := join _ (show y-r ≤ t+1 by omega) lo
  have := nonneg (a := y-r) (b := t+1) fun j _ _ => (range (f y) (f j)).1
  have := Int.mul_le_mul_of_nonneg_left
    (show span (fun j => same (f y) (f j)) (t+1) y ≤ behind f r y by omega) pays
  rw [scale] at old
  grind

/-- The paper's B_m: the number of positions of a period with b < m. -/
def below (f : Tape) (r n m : Int) : Int := span (fun i => if behind f r i < m then 1 else 0) 0 n

/-- The number of positions of a period with b ≥ ℓ. -/
def above (f : Tape) (r n ℓ : Int) : Int := span (fun i => if ℓ ≤ behind f r i then 1 else 0) 0 n

/-- The charges of a period go to positions with b ≥ ℓ, at most D to each. -/
theorem charges (c : Fair p r D) (D0 : 0 ≤ D) (pos : 0 < n) (per : Period n f) (l0 : 0 ≤ ℓ) (lr : ℓ ≤ r) :
    span (fun v => span (fun i => p (behind f r i) v) 0 n) ℓ r ≤ D*above f r n ℓ := by
  have rad : 0 ≤ r := by omega
  unfold above
  rw [← scale,← exchange _ _ _ _ _ (by omega),congr (by omega) fun i _ _ => (sent c rad l0 lr i).symm,
    recount pos rad fun i t => ?_]
  · refine mono (by omega) fun t _ _ => ?_
    split
    case isTrue => rw [Int.mul_one]; exact received c rad D0 t
    case isFalse h =>
      rw [vanish _ (by omega) fun i lo hi => Classical.byContradiction fun some =>
        h (large c (by omega) (by omega) some)]; omega
  · have : between f (t+n) (i+n) = between f t i := by
      unfold between; rw [show t+n+1 = t+1+n by omega,← shift]; simp only [per _]
    unfold charge; rw [this,per,per,behindPeriod per]

/-- The numbers from 1 to r have a common multiple. -/
theorem multiple (rad : 0 ≤ r) : ∃ D, 0 < D ∧ ∀ m, 1 ≤ m → m ≤ r → m ∣ D := by
  refine climb (P := fun r => ∃ D, 0 < D ∧ ∀ m, 1 ≤ m → m ≤ r → m ∣ D) rad
    ⟨1,by omega,fun m _ _ => by omega⟩ fun x x0 _ ⟨D,D0,all⟩ => ?_
  refine ⟨D*(x+1),Int.mul_pos D0 (by omega),fun m m1 hm => ?_⟩
  by_cases e : m = x+1
  · rw [e]; exact Int.dvd_mul_left _ _
  · exact Int.dvd_trans (all m m1 (by omega)) (Int.dvd_mul_right _ _)

/-- Lemma 2 of the paper. M v / D is the paper's M_v, the largest of the
numbers B_m / m with 1 ≤ m ≤ r-v, and D is a common denominator. At least M_ℓ +
… + M_{r-1} positions of a period have b ≥ ℓ. -/
theorem charging (rad : 0 ≤ r) (pos : 0 < n) (per : Period n f) : ∃ (D : Int) (M : Int → Int), 0 < D ∧
    (∀ v, 0 ≤ v → v < r → (∃ m, 1 ≤ m ∧ m ≤ r-v ∧ m*M v = D*below f r n m) ∧
      ∀ m, 1 ≤ m → m ≤ r-v → D*below f r n m ≤ m*M v) ∧
    ∀ ℓ, 0 ≤ ℓ → ℓ ≤ r → span M ℓ r ≤ D*above f r n ℓ := by
  obtain ⟨D,D0,div⟩ := multiple rad
  -- u m is D B_m / m, and k v is the least m that makes it largest among 1 ≤ m ≤ r-v
  obtain ⟨u,hu⟩ : ∃ u : Int → Int, ∀ m, u m = D/m*below f r n m := ⟨_,fun _ => rfl⟩
  have u0 (m : Int) (m1 : 1 ≤ m) : 0 ≤ u m := hu m ▸ Int.mul_nonneg (Int.ediv_nonneg (by omega) (by omega))
    (nonneg fun _ _ _ => by split <;> omega)
  have whole (m : Int) (m1 : 1 ≤ m) (mr : m ≤ r) : m*u m = D*below f r n m := by
    rw [hu,← Int.mul_assoc,Int.mul_ediv_cancel' (div m m1 mr)]
  have best (v : Int) : ∃ k, 1 ≤ k ∧ k ≤ max 1 (r-v) ∧ (∀ m, 1 ≤ m → m ≤ max 1 (r-v) → u m ≤ u k) ∧
      ∀ j, 1 ≤ j → (∀ m, 1 ≤ m → m ≤ max 1 (r-v) → u m ≤ u j) → k ≤ j := by
    obtain ⟨_,⟨m,m1,hm,rfl⟩,all⟩ := maximum (p := fun x => ∃ m, 1 ≤ m ∧ m ≤ max 1 (r-v) ∧ x = u m)
      (u := span u 1 (max 1 (r-v)+1)) ⟨_,1,by omega,by omega,rfl⟩ (by
        rintro _ ⟨m,m1,hm,rfl⟩; exact single (fun m m1 _ => u0 m m1) m1 (by omega))
    obtain ⟨k,⟨k1,top⟩,low⟩ := least (p := fun k => 1 ≤ k ∧ ∀ m, 1 ≤ m → m ≤ max 1 (r-v) → u m ≤ u k) (u := 1)
      ⟨m,m1,fun j j1 hj => all _ ⟨j,j1,hj,rfl⟩⟩ fun _ h => h.1
    exact ⟨k,k1,Int.le_trans (low m ⟨m1,fun j j1 hj => all _ ⟨j,j1,hj,rfl⟩⟩) hm,top,fun j j1 h => low j ⟨j1,h⟩⟩
  obtain ⟨k,best⟩ := Classical.skolem.1 best
  have part (v : Int) : 0 ≤ D/k v ∧ k v*(D/k v) ≤ D := by
    have := (best v).1
    exact ⟨Int.ediv_nonneg (by omega) (by omega),Int.mul_ediv_self_le (by omega)⟩
  -- a position with b < k v charges D / k v for the value v
  have fair : Fair (fun b v => if v < r ∧ b < k v then D/k v else 0) r D := by
    refine ⟨fun b v => ?_,fun b v some => ?_,fun b v some => ?_,fun a b x v some xv => ?_⟩
    · split
      · exact (part v).1
      · omega
    all_goals
      have ⟨h,bk⟩ : v < r ∧ b < k v := Classical.byContradiction fun no => some (ite_eq_right no)
      have := best v
      try simp only [h,bk,and_self,ite_true]
    · omega
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) (part v).1) (part v).2
    · split
      · have fall := (best v).2.2.2 (k x) (best x).1 fun m m1 hm => (best x).2.2.1 m m1 (by omega)
        have := Int.mul_le_mul_of_nonneg_right fall (part x).1
        have := (part x).2
        exact Int.le_ediv_of_mul_le (by omega) (by rw [Int.mul_comm]; omega)
      · exact (part v).1
  refine ⟨D,fun v => u (k v),D0,fun v lo hi => ?_,fun ℓ l0 lr => ?_⟩
  · obtain ⟨k1,kr,top,_⟩ := best v
    exact ⟨⟨k v,k1,by omega,whole _ k1 (by omega)⟩,fun m m1 hm => by
      rw [← whole m m1 (by omega)]; exact Int.mul_le_mul_of_nonneg_left (top m m1 (by omega)) (by omega)⟩
  · refine Int.le_trans (Int.le_of_eq (congr lr fun v lo hi => ?_)) (charges fair (Int.le_of_lt D0) pos per l0 lr)
    rw [hu]
    unfold below
    rw [← scale]
    exact congr (by omega) fun i _ _ => by grind

end EqualRuns.Word.Convex
