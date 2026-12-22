import Std

/-!
Sums over intervals of integers, with values in a commutative ring.
Negative indices avoid cutting runs or neighborhoods at the choice of
origin of a cyclic sequence.
-/
namespace EqualRuns.Word
open Lean.Grind

def Period {β : Type} (n : Int) (f : Int → β) := ∀ i, f (i+n) = f i

/-- A nonempty set of integers that is bounded below has a least element. -/
theorem least {p : Int → Prop} {u : Int} (some : ∃ x, p x) (bounded : ∀ x, p x → u ≤ x) :
    ∃ x, p x ∧ ∀ y, p y → x ≤ y := by
  obtain ⟨x,hx⟩ := some
  induction h : (x-u).toNat using Nat.strongRecOn generalizing x with
  | ind k ih =>
    by_cases better : ∃ y, p y ∧ y < x
    · obtain ⟨y,hy,lt⟩ := better
      have := bounded y hy
      exact ih (y-u).toNat (by omega) y hy rfl
    · exact ⟨x,hx,fun y hy => Int.le_of_not_gt fun gt => better ⟨y,hy,gt⟩⟩

theorem maximum {p : Int → Prop} {u : Int} (some : ∃ x, p x) (bounded : ∀ x, p x → x ≤ u) :
    ∃ x, p x ∧ ∀ y, p y → y ≤ x := by
  obtain ⟨x,hx,h⟩ := least (p := fun x => p (-x)) (u := -u)
    (some.imp' Neg.neg fun x h => by rwa [Int.neg_neg]) fun x h => by have := bounded _ h; omega
  exact ⟨-x,hx,fun y hy => by have := h (-y) (by rwa [Int.neg_neg]); omega⟩

/-- Induction from the lower end of an interval to the upper end. -/
theorem climb {a b : Int} {P : Int → Prop} (le : a ≤ b) (base : P a)
    (step : ∀ x, a ≤ x → x < b → P x → P (x+1)) : P b := by
  have aux (k : Nat) (h : a+k ≤ b) : P (a+k) := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      rw [Int.natCast_succ,← Int.add_assoc]
      exact step _ (by omega) (by omega) (ih (by omega))
  simpa only [show a+((b-a).toNat:Int)=b by omega] using aux (b-a).toNat (by omega)

/-- Induction from the upper end of an interval to the lower end. -/
theorem descend {a b : Int} {P : Int → Prop} (le : a ≤ b) (base : P b)
    (step : ∀ x, a < x → x ≤ b → P x → P (x-1)) : P a := by
  have := climb (P := fun x => P (a+b-x)) le (by rwa [show a+b-a = b by omega]) fun x lo hi ih => by
    have := step _ (by omega) (by omega) ih
    rwa [show a+b-x-1 = a+b-(x+1) by omega] at this
  rwa [show a+b-b = a by omega] at this

/-- Induction from a in both directions. -/
theorem everyInt {P : Int → Prop} {a : Int} (base : P a) (step : ∀ x, P x ↔ P (x+1)) (x : Int) : P x := by
  rcases Int.le_total a x with le | le
  · exact climb le base fun x _ _ => (step x).1
  · exact descend le base fun x _ _ h => (step _).2 (by rwa [Int.sub_add_cancel])

/-- A function that grows by s over n steps grows by c*s over c*n steps. -/
theorem wraps {g : Int → Int} {n s : Int} (h : ∀ i, g (i+n) = g i+s) (i c : Int) : g (i+c*n) = g i+c*s := by
  refine everyInt (P := fun c => g (i+c*n) = g i+c*s) (a := 0) (by simp) (fun c => ?_) c
  rw [Int.add_mul,Int.one_mul,← Int.add_assoc,h,Int.add_mul,Int.one_mul]; omega

/-- What holds on one period holds everywhere. -/
theorem everywhere {P : Int → Prop} {a n : Int} (pos : 0 < n) (per : ∀ i, P (i+n) ↔ P i)
    (h : ∀ i, a ≤ i → i < a+n → P i) (i : Int) : P i := by
  refine everyInt (P := fun a => ∀ i, a ≤ i → i < a+n → P i) h
    (fun a => ⟨fun h i lo hi => ?_,fun h i lo hi => ?_⟩) i i (by omega) (by omega)
  · by_cases e : i = a+n
    · rw [e,per]; exact h a (by omega) (by omega)
    · exact h i (by omega) (by omega)
  · by_cases e : i = a
    · rw [e,← per]; exact h _ (by omega) (by omega)
    · exact h i (by omega) (by omega)

section
variable {α : Type} [CommRing α] {a b c d n : Int} {f g : Int → α}

def count (f : Int → α) (a : Int) : Nat → α
  | 0 => 0
  | n+1 => count f a n + f (a+n)

/-- The sum of f i over a ≤ i < b. -/
def span (f : Int → α) (a b : Int) : α := count f a (b-a).toNat

@[simp] theorem nil (f : Int → α) (a : Int) : span f a a = 0 := by simp [span,count]

theorem last (f : Int → α) (le : a ≤ b) : span f a (b+1) = span f a b + f b := by
  unfold span
  rw [show (b+1-a).toNat=(b-a).toNat+1 by omega,count,show a+↑(b-a).toNat=b by omega]

theorem join (f : Int → α) (ab : a ≤ b) (bc : b ≤ c) :
    span f a c = span f a b + span f b c := by
  refine climb (P := fun x => span f a x = span f a b + span f b x) bc ?_ ?_
  · rw [nil]; grind
  · intro x lo _ ih
    rw [last f (by omega),last f lo,ih]; grind

theorem first (f : Int → α) (lt : a < b) : span f a b = f a + span f (a+1) b := by
  rw [join f (show a ≤ a+1 by omega) (by omega),last f (Int.le_refl a),nil]; grind

theorem congr (ab : a ≤ b) (h : ∀ i, a ≤ i → i < b → f i = g i) : span f a b = span g a b := by
  refine climb (P := fun x => span f a x = span g a x) ab (by simp) ?_
  intro x lo hi ih
  rw [last f lo,last g lo,ih,h x lo hi]

theorem add (f g : Int → α) (a b : Int) :
    span (fun i => f i + g i) a b = span f a b + span g a b := by
  unfold span
  generalize (b-a).toNat = k
  induction k with
  | zero => simp only [count]; grind
  | succ k ih => simp only [count,ih]; grind

theorem scale (v : α) (f : Int → α) (a b : Int) :
    span (fun i => v*f i) a b = v*span f a b := by
  unfold span
  generalize (b-a).toNat = k
  induction k with
  | zero => simp only [count]; grind
  | succ k ih => simp only [count,ih]; grind

theorem sub (f g : Int → α) (a b : Int) :
    span (fun i => f i - g i) a b = span f a b - span g a b := by
  unfold span
  generalize (b-a).toNat = k
  induction k with
  | zero => simp only [count]; grind
  | succ k ih => simp only [count,ih]; grind

theorem shift (f : Int → α) (a b h : Int) :
    span (fun i => f (i+h)) a b = span f (a+h) (b+h) := by
  unfold span
  rw [show b+h-(a+h)=b-a by omega]
  generalize (b-a).toNat = k
  induction k with
  | zero => simp only [count]
  | succ k ih => rw [count,count,ih,show a+k+h=a+h+k by omega]

theorem reverse (g : Int → α) (ab : a ≤ b) (x : Int) :
    span (fun i => g (x-i)) a b = span g (x-b+1) (x-a+1) := by
  refine climb (P := fun b => span (fun i => g (x-i)) a b = span g (x-b+1) (x-a+1)) ab (by simp) ?_
  intro y lo _ ih
  rw [last _ lo,ih,first g (show x-(y+1)+1 < x-a+1 by omega),show x-(y+1)+1=x-y by omega]
  grind

/-- All periods have the same sum. -/
theorem cycle (pos : 0 < n) (per : Period n f) (a : Int) : span f a (a+n) = span f 0 n := by
  have one (x : Int) : span f (x+1) (x+1+n) = span f x (x+n) := by
    have := first f (show x < x+n+1 by omega)
    rw [last _ (show x ≤ x+n by omega),per] at this
    grind
  exact everyInt (P := fun x => span f x (x+n) = span f 0 n) (by rw [Int.zero_add]) (fun x => by rw [one]) a

theorem slide (pos : 0 < n) (per : Period n f) (h : Int) : span (fun i => f (i+h)) 0 n = span f 0 n := by
  rw [shift,Int.zero_add,Int.add_comm n,cycle pos per]

theorem telescope (g : Int → α) (le : a ≤ b) : span (fun i => g (i+1) - g i) a b = g b - g a := by
  refine climb (P := fun b => span (fun i => g (i+1) - g i) a b = g b - g a) le (by rw [nil]; grind) ?_
  intro x lo _ ih
  rw [last _ lo,ih]; grind

theorem zeros (a b : Int) : span (fun _ => (0:α)) a b = 0 := by
  have := scale (0:α) (fun _ => 0) a b
  grind

theorem vanish (f : Int → α) (le : a ≤ b) (no : ∀ j, a ≤ j → j < b → f j = 0) : span f a b = 0 :=
  (congr (g := fun _ => 0) le no).trans (zeros a b)

/-- A sum with one term. -/
theorem oneTerm (f : Int → α) (lo : a ≤ c) (hi : c < b) (rest : ∀ i, a ≤ i → i < b → i ≠ c → f i = 0) :
    span f a b = f c := by
  rw [join f lo (Int.le_of_lt hi),first f hi,vanish f lo fun i l h => rest i l (by omega) (by omega),
    vanish f (by omega) fun i l h => rest i (by omega) h (by omega)]
  grind

theorem twoTerms (f : Int → α) (lo : a ≤ c) (mid : c < d) (hi : d < b)
    (rest : ∀ i, a ≤ i → i < b → i ≠ c → i ≠ d → f i = 0) : span f a b = f c + f d := by
  rw [join f (show a ≤ c+1 by omega) (show c+1 ≤ b by omega),
    oneTerm f lo (by omega) fun i l h ne => rest i l (by omega) ne (by omega),
    oneTerm f (show c+1 ≤ d by omega) hi fun i l h ne => rest i (by omega) h (by omega) ne]

theorem exchange (f : Int → Int → α) (a b c d : Int) (ab : a ≤ b) :
    span (fun i => span (f i) c d) a b = span (fun j => span (fun i => f i j) a b) c d := by
  refine climb (P := fun x => span (fun i => span (f i) c d) a x =
    span (fun j => span (fun i => f i j) a x) c d) ab (by simp only [nil,zeros]) ?_
  intro x lo _ ih
  rw [last _ lo,ih,← add]
  simp only [last _ lo]

variable [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]

theorem mono (ab : a ≤ b) (h : ∀ i, a ≤ i → i < b → f i ≤ g i) : span f a b ≤ span g a b := by
  refine climb (P := fun x => span f a x ≤ span g a x) ab (by rw [nil,nil]; grind) ?_
  intro x lo hi ih
  rw [last f lo,last g lo]; grind

theorem nonneg (h : ∀ i, a ≤ i → i < b → 0 ≤ f i) : 0 ≤ span f a b := by
  rcases Int.le_total a b with le | le
  · simpa only [zeros] using mono (f := fun _ => 0) le h
  · unfold span; rw [show (b-a).toNat = 0 by omega,count]; grind

/-- One term is at most the sum when no term is negative. -/
theorem single (h : ∀ i, a ≤ i → i < b → 0 ≤ f i) (lo : a ≤ c) (hi : c < b) : f c ≤ span f a b := by
  have := nonneg fun i l (r : i < c) => h i l (by omega)
  have := nonneg fun i (l : c+1 ≤ i) r => h i (by omega) r
  rw [join f lo (Int.le_of_lt hi),first f hi]; grind

end

variable {a b u v : Int} {p : Int → Int}

theorem constant (z : Int) (ab : a ≤ b) : span (fun _ => z) a b = (b-a)*z := by
  refine climb (P := fun x => span (fun _ => z) a x = (x-a)*z) ab (by simp) ?_
  intro x lo _ ih
  rw [last _ lo,ih]; grind

theorem ones (g : Int → Int) (le : u ≤ v) (all : ∀ i, u ≤ i → i < v → g i = 1) :
    span g u v = v-u := by
  rw [congr (g := fun _ => 1) le all,constant _ le,Int.mul_one]

/-- Growth at every step adds up. -/
theorem grows (le : a ≤ b) (step : ∀ i, a ≤ i → i < b → p i < p (i+1)) : p a+(b-a) ≤ p b :=
  climb (P := fun b => p a+(b-a) ≤ p b) le (by omega) fun x lo hi ih => by have := step x lo hi; omega

/-- A sum over consecutive pieces. -/
theorem pieces (g : Int → Int) (le : a ≤ b) (step : ∀ i, a ≤ i → i < b → p i < p (i+1)) :
    span g (p a) (p b) = span (fun i => span g (p i) (p (i+1))) a b := by
  refine climb (P := fun b => (∀ i, a ≤ i → i < b → p i < p (i+1)) →
    span g (p a) (p b) = span (fun i => span g (p i) (p (i+1))) a b) le (fun _ => by simp)
    (fun x lo _ ih step => ?_) step
  have := step x lo (by omega)
  have := grows lo fun i l h => step i l (by omega)
  rw [last _ lo,← ih fun i l h => step i l (by omega),join g (show p a ≤ p x by omega) (by omega)]

end EqualRuns.Word
