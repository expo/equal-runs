import EqualRuns.Word.Pairs

/-!
What changes when one position of a periodic word changes its color.
-/
namespace EqualRuns.Word
variable {f : Tape} {n p r k i : Int}

/-- The number of positions within distance r of position i that have its
color. -/
def near (f : Tape) (r i : Int) := ahead f r i + behind f r i

theorem window (f : Tape) (rad : 0 ≤ r) (i : Int) :
    near f r i + 1 = span (fun j => same (f i) (f j)) (i-r) (i+r+1) := by
  have after := shift (fun j => same (f i) (f j)) 1 (r+1) i
  rw [show 1+i = i+1 by omega,show r+1+i = i+r+1 by omega] at after
  unfold near ahead behind
  rw [join (c := i+r+1) _ (show i-r ≤ i by omega) (by omega),first _ (show i < i+r+1 by omega),self,← after]
  simp only [Int.add_comm i]
  omega

/-- The word f with the color of position p and its translates by n changed. -/
def flip (f : Tape) (n p i : Int) := if (i-p)%n = 0 then !(f i) else f i

theorem flipPeriod (per : Period n f) (p : Int) : Period n (flip f n p) := by
  intro i
  unfold flip
  rw [per,show i+n-p=i-p+1*n by omega,Int.add_mul_emod_self_right]

theorem atFlip (f : Tape) (n p : Int) : flip f n p p = !(f p) := by simp [flip]

theorem offFlip (f : Tape) (lo : p-n < i) (hi : i < p+n) (ne : i ≠ p) : flip f n p i = f i :=
  ite_eq_right fun e => by
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.dvd_of_emod_eq_zero e) (by omega)
    omega

/-- The number of equal pairs at distance k. -/
def lag (f : Tape) (n k : Int) := span (fun i => same (f i) (f (i+k))) 0 n

theorem lagChange (per : Period n f) (lo : 0 < k) (hi : k < n) (p : Int) :
    lag (flip f n p) n k = lag f n k + (2 - 2*(same (f p) (f (p+k)) + same (f p) (f (p-k)))) := by
  have turn := cycle (by omega) (samePeriod (flipPeriod per p) k) (p-k)
  have old := cycle (by omega) (samePeriod per k) (p-k)
  have := twoTerms (fun i => same (flip f n p i) (flip f n p (i+k)) - same (f i) (f (i+k)))
    (Int.le_refl (p-k)) (show p-k < p by omega) (show p < p-k+n by omega) fun i l h n1 n2 => by
      rw [offFlip f (by omega) (by omega) n2,offFlip f (by omega) (by omega) (by omega),Int.sub_self]
  rw [sub,turn,old,Int.sub_add_cancel,atFlip,offFlip f (by omega) (by omega) (by omega),
    offFlip f (by omega) (by omega) (by omega),symm (f (p-k)),symm (f (p-k)),other,other] at this
  unfold lag
  omega

theorem change (per : Period n f) (short : r < n) (rad : 0 ≤ r) (p : Int) :
    pairs (flip f n p) n r = pairs f n r + 2*(r-near f r p) := by
  have := congr (show 1 ≤ r+1 by omega) fun k l h => lagChange per (show 0 < k by omega) (show k < n by omega) p
  rw [add,sub,constant _ (by omega),scale,add,reverse (fun j => same (f p) (f j)) (by omega) p,
    show p-(r+1)+1=p-r by omega,Int.sub_add_cancel] at this
  rw [cross _ _ _ (by omega),cross _ _ _ (by omega)]
  unfold near ahead behind lag at *
  omega

end EqualRuns.Word
