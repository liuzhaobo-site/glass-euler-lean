import FamilyLimit12
open Real Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section
namespace Glass.TrainMesh12
open New12 Launch12 Initial12
variable {γ E : ℝ}

/-- Sequential compactness and admissibility for arbitrary varying inputs,
with convergence of the full six-unit initial profiles. -/
theorem full_input_compact (hg : 1 < γ) (hE : 0 < E)
    (hphys : closedBall (reference γ) E ⊆ {u | Physical γ u})
    {V : ℕ → Path} {g : Profile} (hgI : Integrable g (dx 6))
    (hA : ∀ j, Admissible γ 6 8 (V j))
    (hBudget : ∀ j, Budget 6 8 (reference γ) E (V j))
    (hLip : ∀ j, LipBound 6 8 E (V j))
    (hdata₀ : Tendsto (fun j => l1 6 (V j 0) g) atTop (𝓝 0)) :
    ∃ (U : Path) (k : ℕ → ℕ), StrictMono k ∧ Admissible γ 6 8 U ∧
      Budget 6 8 (reference γ) E U ∧ LipBound 6 8 E U ∧
      SliceEq 6 (U 0) g ∧
      ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 8, l1 6 (V (k j) t) (U t) < ζ := by
  obtain ⟨U,k,hk',hB,hL,hlim⟩ := budget_compact (by norm_num : (0:ℝ) < 6)
    hE hBudget hLip
  have hρ : 0 ≤ E := hE.le
  have hmem {V : Path} (h : Budget 6 8 (reference γ) (E) V) (t : ℝ) (ht : t ∈ Icc 0 8) :
      ∀ᵐ x ∂dx 6, V t x ∈ closedBall (reference γ) (E) := by
    filter_upwards [near_ae hρ (h.2 t ht)] with x hx
    rw [mem_closedBall,dist_eq_norm]; exact hx
  have hlim' (t : ℝ) (ht : t ∈ Icc 0 8) :
      Tendsto (fun j => l1 6 (V (k j) t) (U t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [hlim e he] with j hj
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
    exact hj t ht
  obtain ⟨W,hW,hEq⟩ := admissible_closed hg (by norm_num) (by norm_num)
    (isCompact_closedBall _ _) hphys (fun j => hA (k j))
    (fun j => hmem (hBudget (k j))) (fun j => (hBudget (k j)).1)
    (hmem hB) hB.1 hlim'
  have h0 : (0:ℝ) ∈ Icc 0 8 := by norm_num
  have hdata := hdata₀.comp hk'.tendsto_atTop
  have he : SliceEq 6 (U 0) g := by
    apply l1_zero_eq (hB.1 0 h0).1 hgI
    have h := l1_tendsto (fun j => ((hBudget (k j)).1 0 h0).1)
      (fun j => ((hBudget (k j)).1 0 h0).1) (hB.1 0 h0).1 hgI
      (hlim' 0 h0) hdata
    exact tendsto_nhds_unique h (by simp [l1])
  have hBW : Budget 6 8 (reference γ) (E) W := by
    refine ⟨?_,fun t ht => near_slice_eq (hB.2 t ht) (hEq t ht).symm⟩
    intro t ht
    refine ⟨(near_slice_eq (hB.2 t ht) (hEq t ht).symm).1,?_⟩
    have h₁ := (hB.1 t ht).2
    apply h₁.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact l1_of_eq (hEq s hs).symm (hEq t ht).symm
  refine ⟨W,k,hk',hW,hBW,?_,(hEq 0 h0).trans he,?_⟩
  · intro s hs t ht
    rw [l1_of_eq (hEq t ht) (hEq s hs)]
    exact hL s hs t ht
  intro ζ hζ
  filter_upwards [hlim ζ hζ] with j hj t ht
  rw [l1_of_eq EventuallyEq.rfl (hEq t ht)]
  exact hj t ht
end Glass.TrainMesh12

