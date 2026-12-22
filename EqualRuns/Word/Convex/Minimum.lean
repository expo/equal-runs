import EqualRuns.Word.Convex.Blocks
import EqualRuns.Word.Convex.Charging

/-!
Theorem 1 of the paper: equal runs minimize the mean cost over all periodic
words, for every nondecreasing cost of the number of backward matches.
Lemma 2 gives a collection of runs with the total length of the word that
has, for every ℓ, at most as many values b ≥ ℓ as the word. So the word costs
at least as much as these runs, and hence as the best run length. All numbers
of runs are multiplied by a common denominator.
-/
namespace EqualRuns.Word.Convex
variable {f : Tape} {r n a b : Int}

/-- The number of values b ≥ ℓ in a run of R positions when all runs have
length R. -/
def long (r ℓ R : Int) : Int := span (fun j => if ℓ ≤ max j (r-R) then 1 else 0) 0 R

theorem longEq (ℓ : Int) {R : Int} (R0 : 0 ≤ R) (short : R ≤ r) :
    long r ℓ R = if ℓ ≤ r-R then R else max 0 (R-ℓ) := by
  refine climb (P := fun x => span (fun j => if ℓ ≤ max j (r-R) then (1:Int) else 0) 0 x =
    if ℓ ≤ r-R then x else max 0 (x-ℓ)) R0 (by rw [nil]; omega) fun x lo _ ih => ?_
  rw [last _ lo,ih]; omega

/-- If C v runs are longer than v, then C (R-1) - C R runs have length R. -/
theorem abel {C : Int → Int} (none : C r = 0) (G : Int → Int) (le : a ≤ r) :
    span (fun R => (C (R-1) - C R)*G R) (a+1) (r+1) = C a*G a + span (fun v => C v*(G (v+1) - G v)) a r := by
  refine descend (P := fun a => span (fun R => (C (R-1) - C R)*G R) (a+1) (r+1) =
    C a*G a + span (fun v => C v*(G (v+1) - G v)) a r) le (by rw [nil,nil,none]; omega) fun x _ hx ih => ?_
  rw [Int.sub_add_cancel,first _ (show x < r+1 by omega),ih,first _ (show x-1 < r by omega),Int.sub_add_cancel]
  grind

/-- The collection of runs in the proof of Theorem 1, in which C v runs are
longer than v. With h = r/2, the paper has C v = M_v for h < v < r, and C h, the
number of all runs, is such that the total length is n. -/
theorem collection (rad : 1 ≤ r) (pos : 0 < n) (per : Period n f) : ∃ (D : Int) (C : Int → Int), 0 < D ∧
    C r = 0 ∧ (∀ v, r/2 ≤ v → v < r → C (v+1) ≤ C v) ∧ (r/2+1)*C (r/2) + span C (r/2+1) r = D*n ∧
    (∀ ℓ, r/2 < ℓ → ℓ ≤ r → span C ℓ r ≤ D*above f r n ℓ) ∧
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ r/2 → D*below f r n ℓ ≤ ℓ*C (r-ℓ) := by
  obtain ⟨D,M,D0,top,lem⟩ := charging (show 0 ≤ r by omega) pos per
  have M0 (v : Int) (lo : 0 ≤ v) (hi : v < r) : 0 ≤ M v := by
    have := (top v lo hi).2 1 (by omega) (by omega)
    have := Int.mul_nonneg (Int.le_of_lt D0) (show 0 ≤ below f r n 1 from nonneg fun _ _ _ => by split <;> omega)
    omega
  have fall (u v : Int) (lo : 0 ≤ u) (uv : u ≤ v) (hi : v < r) : M v ≤ M u := by
    obtain ⟨m,m1,mr,e⟩ := (top v (by omega) hi).1
    have := (top u lo (by omega)).2 m m1 (by omega)
    exact Int.le_of_mul_le_mul_left (show m*M v ≤ m*M u by omega) (by omega)
  generalize hh : r/2 = h
  have grow {x y : Int} (le : x ≤ y) : (h+1)*x ≤ (h+1)*y := Int.mul_le_mul_of_nonneg_left le (by omega)
  obtain ⟨C,Ch,Cr,Cv⟩ : ∃ C : Int → Int, C h = D*n - span M (h+1) r ∧ C r = 0 ∧
      ∀ v, h < v → v < r → C v = (h+1)*M v :=
    ⟨fun v => if v = h then D*n - span M (h+1) r else if v < r then (h+1)*M v else 0,by grind⟩
  have sums (ℓ : Int) (lo : h < ℓ) (hi : ℓ ≤ r) : span C ℓ r = (h+1)*span M ℓ r := by
    rw [← scale]; exact congr hi fun v a b => Cv v (by omega) b
  have most (v : Int) (lo : h ≤ v) (hi : v < r) : (h+1)*M v ≤ C v := by
    by_cases e : v = h
    · have all := lem 0 (Int.le_refl 0) (by omega)
      have low := mono (f := fun _ => M h) (g := M) (show 0 ≤ h+1 by omega) fun v a b =>
        fall v h a (by omega) (by omega)
      have : above f r n 0 = n := (ones _ (by omega) fun i _ _ => ite_eq_left
        (behindRange f (show 0 ≤ r by omega) i).1).trans (Int.sub_zero n)
      rw [constant _ (by omega),Int.sub_zero] at low
      rw [this,join M (show 0 ≤ h+1 by omega) (by omega)] at all
      rw [e,Ch]; omega
    · rw [Cv v (by omega) hi]; exact Int.le_refl _
  refine ⟨(h+1)*D,C,Int.mul_pos (by omega) D0,Cr,fun v lo hi => ?_,?_,fun ℓ lo hi => ?_,fun ℓ l1 lh => ?_⟩
  · have := most v lo hi
    by_cases e : v+1 = r
    · have := grow (M0 v (by omega) hi); rw [e,Cr]; omega
    · have := grow (fall v (v+1) (by omega) (by omega) (by omega)); rw [Cv _ (by omega) (by omega)]; omega
  · rw [sums _ (by omega) (by omega),Ch,← Int.mul_add,Int.sub_add_cancel,Int.mul_assoc]
  · rw [sums _ lo hi,Int.mul_assoc]; exact grow (lem ℓ (by omega) hi)
  · have h1 := Int.mul_le_mul_of_nonneg_left (most (r-ℓ) (by omega) (by omega)) (show 0 ≤ ℓ by omega)
    have h2 := grow ((top (r-ℓ) (by omega) (by omega)).2 ℓ l1 (by omega))
    rw [Int.mul_left_comm] at h1; rw [Int.mul_assoc]; omega

/-- The runs in the proof of Theorem 1: L R runs of each length R. Their total
length is D n, and at most as many of their values are ≥ ℓ as in D periods of
the word, for every ℓ. -/
theorem runs (rad : 1 ≤ r) (pos : 0 < n) (per : Period n f) : ∃ (D : Int) (L : Int → Int), 0 < D ∧
    (∀ R, r/2 < R → R ≤ r → 0 ≤ L R) ∧ span (fun R => L R*R) (r/2+1) (r+1) = D*n ∧
    ∀ ℓ, span (fun R => L R*long r ℓ R) (r/2+1) (r+1) ≤ D*above f r n ℓ := by
  obtain ⟨D,C,D0,none,fall,size,large,small⟩ := collection rad pos per
  generalize hh : r/2 = h at *
  have total : span (fun R => (C (R-1) - C R)*R) (h+1) (r+1) = D*n := by
    rw [abel none (fun R => R) (by omega),← size,congr (g := C) (by omega) fun v _ _ => by
      rw [show v+1-v = 1 by omega,Int.mul_one],first C (by omega),Int.add_mul,Int.one_mul,Int.mul_comm h]
    omega
  refine ⟨D,fun R => C (R-1) - C R,D0,fun R lo hi => ?_,total,fun ℓ => ?_⟩
  · have := fall (R-1) (by omega) (by omega); rw [Int.sub_add_cancel] at this; dsimp only; omega
  have few : 0 ≤ D*above f r n ℓ := Int.mul_nonneg (by omega) (nonneg fun _ _ _ => by split <;> omega)
  by_cases big : h < ℓ
  · -- a run of length R has a value ≥ ℓ at each v with ℓ ≤ v < R
    rw [congr (g := fun R => (C (R-1) - C R)*max 0 (R-ℓ)) (by omega) fun R a b => by
        rw [longEq ℓ (by omega) (by omega),ite_eq_right (by omega)],
      abel none (fun R => max 0 (R-ℓ)) (by omega),show max 0 (h-ℓ) = 0 by omega,Int.mul_zero,Int.zero_add]
    have off (v : Int) (a : v < ℓ) : C v*(max 0 (v+1-ℓ) - max 0 (v-ℓ)) = 0 := by
      rw [show max 0 (v+1-ℓ) - max 0 (v-ℓ) = 0 by omega,Int.mul_zero]
    by_cases lr : ℓ ≤ r
    · rw [join _ (show h ≤ ℓ by omega) lr,vanish _ (by omega) fun v _ b => off v b,
        congr (g := C) lr fun v a b => by rw [show max 0 (v+1-ℓ) - max 0 (v-ℓ) = 1 by omega,Int.mul_one],
        Int.zero_add]
      exact large ℓ big lr
    · rw [vanish _ (by omega) fun v a b => off v (by omega)]; exact few
  · -- a run longer than r-ℓ has ℓ values < ℓ, and a shorter one has none
    rw [congr (g := fun R => (C (R-1) - C R)*R - (C (R-1) - C R)*(if r-ℓ < R then ℓ else 0)) (by omega)
        fun R a b => by rw [longEq ℓ (by omega) (by omega),← Int.mul_sub]; exact congrArg _ (by omega),
      sub,total,abel none (fun R => if r-ℓ < R then ℓ else 0) (by omega),ite_eq_right (by omega),Int.mul_zero,
      Int.zero_add]
    have split : D*n = D*below f r n ℓ + D*above f r n ℓ := by
      unfold below above
      rw [← Int.mul_add,← add,ones _ (by omega) fun i _ _ => by omega,Int.sub_zero]
    by_cases l1 : 1 ≤ ℓ
    · rw [oneTerm (c := r-ℓ) _ (by omega) (by omega) fun v a b ne => by
          rw [show (if r-ℓ < v+1 then ℓ else 0) - (if r-ℓ < v then ℓ else 0) = 0 by omega,Int.mul_zero],
        show (if r-ℓ < r-ℓ+1 then ℓ else 0) - (if r-ℓ < r-ℓ then ℓ else 0) = ℓ by omega,Int.mul_comm (C _)]
      have := small ℓ l1 (by omega); omega
    · have : below f r n ℓ = 0 := vanish _ (by omega) fun i _ _ => ite_eq_right (by
        have := behindRange f (show 0 ≤ r by omega) i; omega)
      rw [vanish _ (by omega) fun v a b => by
        rw [show (if r-ℓ < v+1 then ℓ else 0) - (if r-ℓ < v then ℓ else 0) = 0 by omega,Int.mul_zero]]
      rw [this,Int.mul_zero] at split; omega

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
open Lean.Grind
variable {α : Type} [CommRing α]

theorem weigh (w : Int → Int) (x : α) (a b : Int) :
    span (fun i => ((w i : Int):α)*x) a b = ((span w a b : Int):α)*x := by
  unfold span
  generalize (b-a).toNat = k
  induction k with
  | zero => simp only [count,Ring.intCast_zero]; grind
  | succ k ih => simp only [count,ih,Ring.intCast_add]; grind

theorem flat (x : α) {a b : Int} (ab : a ≤ b) : span (fun _ => x) a b = ((b-a : Int):α)*x := by
  have := weigh (fun _ => 1) x a b
  rw [constant _ ab,Int.mul_one] at this
  rw [← this]
  exact congr ab fun _ _ _ => by grind

/-- Raising the cost of all values above x by φ (x+1) - φ x. -/
theorem raise (φ : Int → α) (s : Int → Int) (x : Int) (ab : a ≤ b) :
    span (fun i => φ (min (s i) (x+1))) a b = span (fun i => φ (min (s i) x)) a b +
      ((span (fun i => if x+1 ≤ s i then 1 else 0) a b : Int):α)*(φ (x+1) - φ x) := by
  rw [← weigh,← add]
  refine congr ab fun i _ _ => ?_
  by_cases h : x+1 ≤ s i
  · rw [show min (s i) (x+1) = x+1 by omega,show min (s i) x = x by omega,ite_eq_left h,Ring.intCast_one]; grind
  · rw [show min (s i) (x+1) = s i by omega,show min (s i) x = s i by omega,ite_eq_right h,Ring.intCast_zero]; grind

variable [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α] {φ : Int → α}

/-- Nondecreasing on 0, …, r. -/
def Rising (φ : Int → α) (r : Int) : Prop := ∀ v, 0 ≤ v → v < r → φ v ≤ φ (v+1)

/-- Corollary 4 of the paper, for all nondecreasing costs at once: D periods
of the word cost at least as much as L R runs of each length R. The paper's
weight θ_R is L R*R/(D n). -/
theorem mixture (rad : 1 ≤ r) (pos : 0 < n) (per : Period n f) : ∃ (D : Int) (L : Int → Int), 0 < D ∧
    (∀ R, r/2 < R → R ≤ r → 0 ≤ L R) ∧ span (fun R => L R*R) (r/2+1) (r+1) = D*n ∧
    ∀ φ : Int → α, Rising φ r →
      span (fun R => ((L R : Int):α)*runCost φ r R) (r/2+1) (r+1) ≤ (D:α)*paid φ f r n := by
  obtain ⟨D,L,D0,L0,total,few⟩ := runs rad pos per
  refine ⟨D,L,D0,L0,total,fun φ rise => ?_⟩
  have b := behindRange f (show 0 ≤ r by omega)
  -- P x is the claim for the cost φ (min b x)
  obtain ⟨P,hP⟩ : ∃ P : Int → Prop, ∀ x, P x ↔
      span (fun R => ((L R : Int):α)*span (fun j => φ (min (max j (r-R)) x)) 0 R) (r/2+1) (r+1) ≤
        (D:α)*span (fun i => φ (min (behind f r i) x)) 0 n := ⟨_,fun _ => Iff.rfl⟩
  have all : P r := by
    refine climb (a := 0) (by omega) ?_ fun x lo hi ih => ?_ <;> rw [hP] at *
    · rw [congr (g := fun R => ((L R*R : Int):α)*φ 0) (by omega) fun R lo hi => by
          rw [congr (g := fun _ => φ 0) (by omega) fun j _ _ => by rw [show min (max j (r-R)) 0 = 0 by omega],
            flat _ (by omega),Ring.intCast_mul,Int.sub_zero]; grind,
        weigh,total,congr (g := fun _ => φ 0) (by omega) fun i _ _ => by
          rw [show min (behind f r i) 0 = 0 by have := b i; omega],flat _ (by omega),Ring.intCast_mul,Int.sub_zero]
      grind
    · have cast := OrderedRing.nonneg_intCast_of_nonneg (R := α) (D*above f r n (x+1) -
        span (fun R => L R*long r (x+1) R) (r/2+1) (r+1)) (by have := few (x+1); omega)
      have := OrderedRing.mul_nonneg cast (show 0 ≤ φ (x+1) - φ x by have := rise x lo hi; grind)
      rw [raise φ (behind f r) x (by omega),congr (g := fun R => ((L R : Int):α)*
          span (fun j => φ (min (max j (r-R)) x)) 0 R + ((L R*long r (x+1) R : Int):α)*(φ (x+1) - φ x))
          (by omega) fun R lo hi => by
        rw [raise φ (fun j => max j (r-R)) x (by omega),Ring.intCast_mul]; unfold long; grind,add,weigh]
      unfold above at this
      grind
  rw [hP,congr (by omega) fun R lo hi => congrArg _ (congr (g := fun j => φ (max j (r-R))) (by omega) fun j _ _ => by
      rw [show min (max j (r-R)) r = max j (r-R) by omega]),
    congr (g := fun i => φ (behind f r i)) (show 0 ≤ n by omega) fun i _ _ => by
      rw [show min (behind f r i) r = behind f r i by have := b i; omega]] at all
  exact all

theorem cancel {x y z : α} (pos : 0 < x) (h : x*y ≤ x*z) : y ≤ z := by
  apply Classical.byContradiction
  intro no
  have := OrderedRing.mul_lt_mul_of_pos_left (show z < y by grind) pos
  grind

/-- Some run length R minimizes the mean cost K R / R among a < R ≤ b. -/
theorem best (K : Int → α) {a b : Int} (lo : 0 ≤ a) (lt : a < b) :
    ∃ R, a < R ∧ R ≤ b ∧ ∀ m, a < m → m ≤ b → (m:α)*K R ≤ (R:α)*K m := by
  refine climb (P := fun b => ∃ R, a < R ∧ R ≤ b ∧ ∀ m, a < m → m ≤ b → (m:α)*K R ≤ (R:α)*K m)
    (show a+1 ≤ b by omega) ⟨a+1,by omega,by omega,fun m _ _ => ?_⟩ ?_
  · rw [show m = a+1 by omega]; grind
  · intro x hx _ ⟨R,aR,Rx,all⟩
    have pos {y : Int} (h : a < y) : (0:α) < (y:α) := OrderedRing.pos_intCast_of_pos _ (by omega)
    by_cases old : ((x+1:Int):α)*K R ≤ (R:α)*K (x+1)
    · exact ⟨R,aR,by omega,fun m lo hi => if e : m = x+1 then e ▸ old else all m lo (by omega)⟩
    · refine ⟨x+1,by omega,by omega,fun m lo hi => if e : m = x+1 then by rw [e]; grind else ?_⟩
      have h1 := OrderedRing.mul_le_mul_of_nonneg_left (all m lo (by omega)) (show 0 ≤ ((x+1:Int):α) by grind)
      have h2 := OrderedRing.mul_le_mul_of_nonneg_left (show (R:α)*K (x+1) ≤ ((x+1:Int):α)*K R by grind)
        (show 0 ≤ (m:α) by grind)
      exact cancel (pos aR) (by grind)

/-- Theorem 1 of the paper: equal runs minimize the mean cost. One run
length R with r/2 < R ≤ r serves for all words f of all periods n, and the
inequality is cost(blocks R)/(2R) ≤ cost(f)/n with denominators cleared.
By `blocksPaid` the cost of blocks R is 2Φ(R). -/
theorem minimum (rad : 1 ≤ r) (rise : Rising φ r) :
    ∃ R, r/2 < R ∧ R ≤ r ∧ ∀ (f : Tape) (n : Int), 0 < n → Period n f →
      (n:α)*paid φ (blocks R) r (2*R) ≤ ((2*R:Int):α)*paid φ f r n := by
  obtain ⟨R,lo,hi,opt⟩ := best (runCost φ r) (a := r/2) (b := r) (by omega) (by omega)
  refine ⟨R,lo,hi,fun f n pos per => ?_⟩
  obtain ⟨D,L,D0,L0,total,all⟩ := mixture (α := α) rad pos per
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left (all φ rise)
    (OrderedRing.nonneg_intCast_of_nonneg (R := α) R (by omega))
  have h2 := mono (show r/2+1 ≤ r+1 by omega) (f := fun m => ((L m*m : Int):α)*runCost φ r R)
    (g := fun m => (R:α)*(((L m : Int):α)*runCost φ r m)) fun m a b => by
      have := OrderedRing.mul_le_mul_of_nonneg_left (opt m (by omega) (by omega))
        (OrderedRing.nonneg_intCast_of_nonneg (R := α) _ (L0 m (by omega) (by omega)))
      grind
  rw [weigh,total,scale,Ring.intCast_mul] at h2
  have := cancel (y := (n:α)*runCost φ r R) (z := (R:α)*paid φ f r n)
    (OrderedRing.pos_intCast_of_pos (R := α) D D0) (by grind)
  rw [blocksPaid φ hi (by omega),show 2*R = R+R by omega,Ring.intCast_add]
  grind

end EqualRuns.Word.Convex
