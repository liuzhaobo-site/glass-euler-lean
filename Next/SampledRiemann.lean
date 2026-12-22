import Next.SampledEdges
import Next.SampleLimit

open Set
namespace Glass

def InitialScalar (f : ℝ → ℝ) (p B : ℝ) : Prop :=
  (∀ x ∈ Ioo 0 1, |f x-p| ≤ B) ∧ eVariationOn f (Ioo 0 1) ≤ ENNReal.ofReal B

theorem sampled_riemann {γ : ℝ} (hg : 1 < γ) (q₀ v₀ S₀ : ℝ) :
    ∃ ε K R : ℝ, 0 < ε ∧ 0 < K ∧ 0 < R ∧
    ∀ (A V : ℝ), 0 ≤ A → A ≤ ε → A ≤ V → V ≤ 1 →
    ∀ q v S : ℝ → ℝ, InitialScalar q q₀ A → InitialScalar v v₀ A → InitialScalar S S₀ V →
    ∀ n : ℕ,
      let u := sampleRow q q₀ n
      let w := sampleRow v v₀ n
      let s := sampleRow S S₀ n
      ∃ Q : ℕ → ℝ,
        (∀ i < n+2,
          starContact γ (u i) (w i) (s i) (u (i+1)) (w (i+1)) (s (i+1)) (Q i) ∧
          |Q i-u i| ≤ R ∧
          (u i = u (i+1) → w i = w (i+1) → Q i = u i ∧
            starJump γ (u i) (s i) (u (i+1)) (s (i+1)) (Q i) = s (i+1)-s i)) ∧
        (∑ i ∈ Finset.range (n+2), (|Q i-u i|+|Q i-u (i+1)|)) ≤ K*A ∧
        (∑ i ∈ Finset.range (n+2), (|Q i-u i|+|Q i-u (i+1)|+
          |starJump γ (u i) (s i) (u (i+1)) (s (i+1)) (Q i)|)) ≤ K*V := by
  obtain ⟨δ,C,R,hδ,hC,hR,H⟩ := finite_riemann hg q₀ S₀
  refine ⟨δ/6,9*C,R,by positivity,by positivity,hR,?_⟩
  intro A V ha hδ' hav hv q v S hq hw hs n u w s
  obtain ⟨hq₁,hq₂⟩ := sampleRow_edges ha ha hq.1 hq.2 n
  obtain ⟨hw₁,_⟩ := sampleRow_edges ha ha hw.1 hw.2 n
  obtain ⟨hs₁,hs₂⟩ := sampleRow_edges (ha.trans hav) (ha.trans hav) hs.1 hs.2 n
  have hac : edgeSum (n+2) u + edgeSum (n+2) w ≤ 6*A :=
    (add_le_add hq₁ hw₁).trans_eq (by ring)
  obtain ⟨Q,hQ,hA,hV⟩ := H (n+2) u w s
    (fun i _ => ⟨(hq₂ i).trans (hav.trans hv),(hs₂ i).trans hv⟩)
    (hac.trans (by linarith only [hδ']))
  refine ⟨Q,fun i hi => ⟨(hQ i hi).1,(hQ i hi).2.1,(hQ i hi).2.2.2⟩,?_,?_⟩
  · rw [mul_comm 9 C,mul_assoc]
    exact hA.trans (mul_le_mul_of_nonneg_left (hac.trans (by linarith only [ha])) hC.le)
  · rw [mul_comm 9 C,mul_assoc]
    exact hV.trans (mul_le_mul_of_nonneg_left
      ((add_le_add hac hs₁).trans (by linarith only [hav])) hC.le)

end Glass

