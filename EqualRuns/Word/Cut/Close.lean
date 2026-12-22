import EqualRuns.Word.Cut.Runs

/-!
The one exception left by `thin`: its two runs sum to exactly r. If they were
shorter, then changing the color of the position just before them, or of the
one just after them, would cost nothing, and doing both would save a pair.
-/
namespace EqualRuns.Word.Cut
variable {f : Tape} {n m r s : Int} {p : Int → Int}

/-- No single change of color helps. -/
theorem calm (h : Pick n r 0 f) (short : r<n) (rad : 0≤r) (x : Int) : near f r x≤r := by
  have := h.2 _ (flipPeriod h.1 x)
  dsimp only at this; rw [change h.1 short rad] at this
  omega

/-- Two free positions of opposite colors cannot lie within r of each other. -/
theorem twoFree (start : Pick n r 0 f) (rad : 0≤r) (wide : 2*r<n) {u v : Int} (lt : u<v)
    (le : v-u≤r) (ne : same (f u) (f v)=0) (a : near f r u=r) (b : near f r v=r) : False := by
  have g0 : Pick n r 0 (flip f n u) := ⟨flipPeriod start.1 _,fun h ok => by
    have := start.2 h ok
    dsimp only at *; rw [change start.1 (by omega) rad,a]; omega⟩
  have over := calm g0 (show r<n by omega) rad v
  have keep (y : Int) := offFlip (n := n) (p := u) (i := y) f
  have wf := window f rad v
  have wg := window (flip f n u) rad v
  have diff := oneTerm (fun j => same (flip f n u v) (flip f n u j)-same (f v) (f j))
    (show v-r≤u by omega) (show u<v+r+1 by omega) fun y l h ne => by
      rw [keep v (by omega) (by omega) (by omega),keep y (by omega) (by omega) ne]; omega
  rw [Word.sub,keep v (by omega) (by omega) (by omega),atFlip,Word.symm (f v) (!(f u)),other,Word.symm (f v),ne] at diff
  rw [keep v (by omega) (by omega) (by omega)] at wg
  omega

/-- The exceptional pair, runs q and q+1, sums to at least r. -/
theorem close (w : Parts f n m p s) (best : Pick n r 0 f) (rad : 0<r) (wide : 2*r<n) (q : Int)
    (left : p (q-1)+r+1≤p (q+1)) (right : p (q+1)+r+1≤p (q+3))
    (cap : ∀ i, p (i+1)-p i≤r+1) : p q+r≤p (q+2) := by
  apply Int.le_of_not_gt; intro gap
  have g1 := w.grow (q-1); have g3 := w.grow (q+1); have g4 := w.grow (q+2)
  have c1 := cap (q-1); have c4 := cap (q+2)
  have b1 {x y} := w.alike (i := q-1) (j := q-1) (x := x) (y := y) (by omega)
  have b3 {x y} := w.alike (i := q-1) (j := q+1) (x := x) (y := y) (by omega)
  have b2 {x y} := w.alike (i := q+2) (j := q) (x := x) (y := y) (by omega)
  have b4 {x y} := w.alike (i := q+2) (j := q+2) (x := x) (y := y) (by omega)
  have k1 := w.color (q-1); have k4 := w.color (q+2)
  rw [Int.sub_add_cancel] at g1 c1 b1 b3 k1
  rw [show q+1+1=q+2 by omega] at g3 b3
  rw [show q+2+1=q+3 by omega] at g4 c4 b2 b4 k4
  generalize p (q-1)=C at *; generalize p q=P at *; generalize p (q+1)=Q at *
  generalize p (q+2)=S at *; generalize p (q+3)=D at *
  have some (x a b : Int) : 0≤span (fun j => same (f x) (f j)) a b := nonneg fun _ _ _ => (range _ _).1
  -- each of the two positions next to the pair has at least r equal positions within r
  have n1 := window f (Int.le_of_lt rad) (P-1)
  have n2 := window f (Int.le_of_lt rad) S
  rw [join _ (show P-1-r≤C by omega) (by omega),join _ (Int.le_of_lt g1) (by omega),
    join _ (show P≤Q by omega) (by omega),join _ (show Q≤S by omega) (by omega),
    ones _ (Int.le_of_lt g1) fun y l h => b1 (by omega) ⟨l,h⟩,
    ones _ (show Q≤S by omega) fun y l h => b3 (by omega) ⟨l,h⟩] at n1
  rw [join _ (show S-r≤P by omega) (by omega),join _ (show P≤Q by omega) (by omega),
    join _ (show Q≤S by omega) (by omega),join _ (show S≤D by omega) (by omega),
    ones _ (show P≤Q by omega) fun y l h => b2 (by omega) ⟨l,h⟩,
    ones _ (show S≤D by omega) fun y l h => b4 (by omega) ⟨l,h⟩] at n2
  have := some (P-1) (P-1-r) C; have := some (P-1) P Q; have := some (P-1) S (P-1+r+1)
  have := some S (S-r) P; have := some S Q S; have := some S D (S+r+1)
  have := calm best (by omega) (Int.le_of_lt rad) (P-1)
  have := calm best (by omega) (Int.le_of_lt rad) S
  exact twoFree best (Int.le_of_lt rad) wide (u := P-1) (v := S) (by omega) (by omega)
    (by have := sameAt (k1 (P-1) (by omega) (by omega)) (k4 S (by omega) (by omega)); unfold alt at this; omega)
    (by omega) (by omega)

end EqualRuns.Word.Cut
