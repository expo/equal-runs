import EqualRuns.Word.Graph

/-!
The conjecture of Dębski, Lonc and Rzążewski, as they state it in
"Sequences of radius k for complete bipartite graphs" (Discrete Appl. Math.
225 (2017); arXiv:1711.05091, after formula (4)): a_k = z_k for every positive
integer k. There a_k is the least normalized weight t_k(C)/|C| of a cycle C in
the de Bruijn graph B_k, where the weight t_k(e) of an edge e counts the
appearances of the first term of e among its other k terms (`Graph.cost`), and

  z_k = min over k/2 ≤ t ≤ k+1 of (C(t,2) + C(k-t+1,2))/t.
-/
namespace EqualRuns.Word.Graph
variable {k : Int}

/-- The binomial coefficient C(m,2). -/
def choose2 (m : Int) : Int := m*(m-1)/2

theorem twice (m : Int) : 2*choose2 m = m*(m-1) := by
  unfold choose2
  obtain ⟨q,h | h⟩ : ∃ q, m = 2*q ∨ m = 2*q+1 := ⟨m/2,by omega⟩ <;> subst h
  · rw [show 2*q*(2*q-1) = 2*(q*(2*q-1)) by grind]; omega
  · rw [show (2*q+1)*(2*q+1-1) = 2*(q*(2*q+1)) by grind]; omega

/-- Twice the numerator of their formula for t is `price k t`. -/
theorem numerator (k t : Int) : 2*(choose2 t + choose2 (k-t+1)) = price k t := by
  have := twice t; have := twice (k-t+1); unfold price; grind

/-- The conjecture: a_k = z_k. Some t with k/2 ≤ t ≤ k+1 gives the least value
z_k of (C(t,2) + C(k-t+1,2))/t over that range. The word of equal runs of
length t is a cycle of length 2t in B_k with normalized weight z_k, so
a_k ≤ z_k. No closed walk in B_k, and so no cycle, has a smaller normalized
weight, so a_k ≥ z_k. The fractions appear with their denominators cleared. -/
theorem conjecture (pos : 0 < k) : ∃ t, k ≤ 2*t ∧ t ≤ k+1 ∧
    (∀ s, k ≤ 2*s → s ≤ k+1 →
      (choose2 t + choose2 (k-t+1))*s ≤ (choose2 s + choose2 (k-s+1))*t) ∧
    Valid (view (blocks t)) k (2*t) ∧ Simple (view (blocks t)) k (2*t) ∧
    cost (view (blocks t)) k (2*t)*t = (choose2 t + choose2 (k-t+1))*(2*t) ∧
    ∀ n v, Valid v k n → 0 < n → (choose2 t + choose2 (k-t+1))*n ≤ cost v k n*t := by
  obtain ⟨t,root,_,path,simple,weight,lower⟩ := minimum pos
  have t0 := root.positive; have below := root.lower; have above := root.upper
  have := root.short; have := root.double
  refine ⟨t,by omega,by omega,fun s _ _ => ?_,path,simple,?_,fun n v walk n0 => ?_⟩
  · have gap : 0 ≤ (s-t)*(2*s*t-k*(k+1)) := by
      rcases Int.lt_trichotomy s t with lt | eq | gt
      · have := Int.mul_le_mul_of_nonneg_right (show 2*s ≤ 2*(t-1) by omega) (Int.le_of_lt t0)
        exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · rw [eq,Int.sub_self,Int.zero_mul]; exact Int.le_refl 0
      · have := Int.mul_le_mul_of_nonneg_left (show t+1 ≤ s by omega) (show 0 ≤ 2*t by omega)
        exact Int.mul_nonneg (by omega) (by grind)
    have better : price k s*t - price k t*s = (s-t)*(2*s*t-k*(k+1)) := by unfold price; grind
    have key : 2*((choose2 s + choose2 (k-s+1))*t) - 2*((choose2 t + choose2 (k-t+1))*s) =
        (s-t)*(2*s*t-k*(k+1)) := by
      rw [← better,← numerator k s,← numerator k t]; grind
    omega
  · have := numerator k t; rw [weight]; grind
  · have := lower n v walk n0
    have left : price k t*n = 2*((choose2 t + choose2 (k-t+1))*n) := by rw [← numerator k t]; grind
    have right : 2*t*cost v k n = 2*(cost v k n*t) := by grind
    omega

end EqualRuns.Word.Graph
