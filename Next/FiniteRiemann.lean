import Next.RiemannStrength
import Mathlib.Algebra.BigOperators.Ring.Finset

open Set
namespace Glass

/-- Sum of absolute consecutive increments including both tail jumps
when indices 0 and n carry the outer states. -/
noncomputable def edgeSum (n : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ Finset.range n, |f i - f (i+1)|

theorem finite_riemann {γ : ℝ} (hg : 1 < γ) (q₀ S₀ : ℝ) :
    ∃ δ K R : ℝ, 0 < δ ∧ 0 < K ∧ 0 < R ∧
    ∀ (n : ℕ) (q v S : ℕ → ℝ),
      (∀ i ≤ n, |q i-q₀| ≤ 1 ∧ |S i-S₀| ≤ 1) →
      edgeSum n q + edgeSum n v ≤ δ →
      ∃ Q : ℕ → ℝ,
        (∀ i < n,
          starContact γ (q i) (v i) (S i) (q (i+1)) (v (i+1)) (S (i+1)) (Q i) ∧
          |Q i-q i| ≤ R ∧
          (∀ w, |w-q i| ≤ R →
            starContact γ (q i) (v i) (S i) (q (i+1)) (v (i+1)) (S (i+1)) w → w = Q i) ∧
          (q i = q (i+1) → v i = v (i+1) → Q i = q i ∧
            starJump γ (q i) (S i) (q (i+1)) (S (i+1)) (Q i) = S (i+1)-S i)) ∧
        (∑ i ∈ Finset.range n, (|Q i-q i|+|Q i-q (i+1)|)) ≤ K*(edgeSum n q + edgeSum n v) ∧
        (∑ i ∈ Finset.range n, (|Q i-q i|+|Q i-q (i+1)|+
          |starJump γ (q i) (S i) (q (i+1)) (S (i+1)) (Q i)|)) ≤
            K*(edgeSum n q + edgeSum n v + edgeSum n S) := by
  obtain ⟨δ,K,R,hδ,hK,hR,H⟩ := riemann_strength hg q₀ S₀
  refine ⟨δ,K,R,hδ,hK,hR,?_⟩
  intro n q v S h hs
  have hb (f : ℕ → ℝ) {i : ℕ} (hi : i < n) : |f i - f (i+1)| ≤ edgeSum n f :=
    Finset.single_le_sum (f := fun j => |f j-f (j+1)|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi)
  choose! Q hQ hr hu hA hB hc using fun (i : ℕ) (hi : i < n) =>
    H _ (v i) _ _ (v (i+1)) _ (h i hi.le).1 (h i hi.le).2
      (h (i+1) hi).1 (h (i+1) hi).2 ((add_le_add (hb q hi) (hb v hi)).trans hs)
  refine ⟨Q,fun i hi => ⟨hQ i hi,hr i hi,hu i hi,hc i hi⟩,?_,?_⟩
  · simp only [edgeSum,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hA i (Finset.mem_range.mp hi)
  · simp only [edgeSum,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_sub_comm (S i)]
    exact hB i (Finset.mem_range.mp hi)

end Glass

