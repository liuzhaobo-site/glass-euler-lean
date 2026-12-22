import JumpAtom12
import SpatialTail12

/-! A spatial slice formula including the exact scalar jump measure.
The sum over ℝ is an unordered absolutely converging real series. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology Classical
namespace Glass.JumpSign12
variable {γ L ρ : ℝ} {p : State} {f : Profile} {ψ : ℝ → ℝ}

private theorem limit_sum {F A : ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ s : Finset ℝ, ∀ t : Finset ℝ, s ⊆ t →
      ∀ᶠ r : ℝ in 𝓝[>] 0, dist (F r) (∑ x ∈ t, A x) < ε) :
    ∃ a, HasSum A a ∧ Tendsto F (𝓝[>] 0) (𝓝 a) := by
  have hc : Cauchy (map F (𝓝[>] (0:ℝ))) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
    obtain ⟨s,hs⟩ := h _ (half_pos he)
    refine ⟨ball (∑ x ∈ s, A x) (ε/2),hs s (Finset.Subset.refl _),?_⟩
    intro x hx y hy
    exact lt_of_le_of_lt (dist_triangle_right x y _) (by
      linarith only [mem_ball.mp hx,mem_ball.mp hy])
  obtain ⟨a,ha⟩ : ∃ a, Tendsto F (𝓝[>] 0) (𝓝 a) := CompleteSpace.complete hc
  refine ⟨a,?_,ha⟩
  change Tendsto (fun s : Finset ℝ => ∑ x ∈ s, A x) atTop (𝓝 a)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨s,hs⟩ := h _ (half_pos he)
  filter_upwards [eventually_ge_atTop s] with t ht
  obtain ⟨r,h₁,h₂⟩ := ((hs t ht).and (Metric.tendsto_nhds.mp ha _ (half_pos he))).exists
  rw [dist_comm] at h₁
  exact (dist_triangle _ (F r) a).trans_lt (by linarith only [h₁,h₂])

theorem spatial_atoms (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Near L p ρ f)
    (hj : SliceSign γ L f) (hd : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioo 0 L) :
    ∃ a : ℝ, HasSum (fun x => ψ x * jumpGain γ L f x) a ∧
      Tendsto (fun h => ∫ y, spatialRate γ ψ f h y ∂dx (L-h)) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨g,heq,ht⟩ := near_traces hr hb
  have hpt (x) (hx : x ∈ Ioo 0 L) :
      Tendsto (fun h => ∫ y in Ioo (x-h) x, spatialRate γ ψ f h y)
        (𝓝[>] 0) (𝓝 (ψ x * jumpGain γ L f x)) := by
    obtain ⟨u,hu,v,hv,htr⟩ := ht x hx
    have htrace := htr.trace hx heq
    obtain ⟨s,hrh,_⟩ := hj x hx u v (hk hu) (hk hv) htrace
    rw [jumpGain_eq hg hr hk hb hrh hx hu hv htrace]
    exact atom_limit hg hr hk hb hd hrh hx hu hv htrace
  apply limit_sum
  intro ε he
  obtain ⟨s,hsub,hwin⟩ := spatial_tail hg hL hr hk hb hd hc hs (half_pos he)
  refine ⟨s,fun t hst => ?_⟩
  let a := t.filter (fun x => x ∈ Ioo 0 L)
  have ha (x) (hx : x ∈ a) : x ∈ Ioo 0 L := (Finset.mem_filter.mp hx).2
  have hn := hwin a (fun x hx => Finset.mem_filter.mpr ⟨hst hx,hsub x hx⟩) ha
  have hsum : (∑ x ∈ t, ψ x * jumpGain γ L f x) = ∑ x ∈ a, ψ x * jumpGain γ L f x := by
    symm
    apply Finset.sum_filter_of_ne
    intro x _ hx
    by_contra h
    exact hx (by simp [jumpGain,h])
  have hlim : Tendsto
      (fun h => ∑ x ∈ a, ∫ y in Ioo (x-h) x, spatialRate γ ψ f h y)
      (𝓝[>] 0) (𝓝 (∑ x ∈ a, ψ x * jumpGain γ L f x)) :=
    tendsto_finsetSum _ (fun x hx => hpt x (ha x hx))
  filter_upwards [hn,Metric.tendsto_nhds.mp hlim _ (half_pos he)] with h h₁ h₂
  rw [hsum]
  refine (dist_triangle _ (∑ x ∈ a, ∫ y in Ioo (x-h) x, spatialRate γ ψ f h y) _).trans_lt ?_
  rw [Real.dist_eq]
  exact (add_lt_add_of_le_of_lt h₁ h₂).trans_eq (add_halves ε)

end Glass.JumpSign12

