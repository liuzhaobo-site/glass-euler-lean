import Paper.Sections.CutDensity

open Set Real Filter MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass

variable {γ : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] {H₀ : ℝ → ℝ}

noncomputable def cutArray (H₀ : ℝ → ℝ) (ω : ℝ) (gap : ι → ι → ℝ) (t : ℝ) (i j : ι) :=
  if i = j then 1 else cutWeight H₀ ω (gap i j) t

theorem cut_integral (hg : 1 < γ) (hc : IsCutProfile H₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω : ℝ, 0 < ω → ∀ V H : ℝ, 2*V ≤ 1 →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gap : ι → ι → ℝ) (m : ℝ → ι → ℝ) (B : ι → ℝ),
    (∀ i, 0 ≤ B i) → (∑ i, B i) ≤ 2*V →
    (∀ t ∈ Ioo 0 H, ∀ i, 0 ≤ m t i ∧ m t i ≤ B i) →
    let p := cutArray H₀ ω gap
    AEStronglyMeasurable (cutSpeedSum γ p m) (volume.restrict (Ioo 0 H)) →
    AEStronglyMeasurable (cutGapSum γ p m) (volume.restrict (Ioo 0 H)) →
    IntegrableOn (cutSpeedSum γ p m) (Ioo 0 H) ∧
    (∫ t in Ioo 0 H, cutSpeedSum γ p m t) ≤ C*V^3 ∧
    IntegrableOn (cutGapSum γ p m) (Ioo 0 H) ∧
    (∫ t in Ioo 0 H, cutGapSum γ p m t) ≤ C*√ω*V^3 := by
  obtain ⟨K,hK,hg',_⟩ := generator_bound hg
  obtain ⟨D,hD,hg''⟩ := cutWeight_bounds hc
  refine ⟨8*K*max 1 D,by positivity,?_⟩
  intro ω hw V H hv ι inst dec gap m B hb ht hm p hs hc'
  have hV : 0 ≤ V := by
    have h := (Finset.sum_nonneg fun i _ => hb i).trans ht
    linarith
  have hp (t : ℝ) (i j : ι) : p t i j ∈ Icc (0:ℝ) 1 := by
    dsimp [p,cutArray]
    split
    · simp
    exact cutWeight_range hc _ _ _
  have hd (t : ℝ) (i j : ι) : DifferentiableAt ℝ (fun s => p s i j) t := by
    by_cases h : i = j
    · simp only [p,cutArray,ite_eq_left h]
      exact differentiableAt_const _
    simp only [p,cutArray,ite_eq_right h]
    exact ((cutWeight_smooth hc ω (gap i j)).differentiable (by simp)) t
  have bound t (hs' : t ∈ Ioo 0 H) := cut_density_bound hg hK.le
    (fun y hy => (hg' (-1) (Or.inl rfl) y hy).2) (p := p) (m := m)
    (hp t) (hd t) (fun i => (hm t hs' i).1) (fun i => (hm t hs' i).2) ht hv
  let w := fun i j t => |deriv (fun s => p s i j) t|
  have h₁ (i j) : Integrable (w i j) ∧ (∫ t, w i j t) ≤ D := by
    by_cases he : i = j
    · simp [w,p,cutArray,he,hD.le]
    simpa only [w,p,cutArray,ite_eq_right he] using (hg'' ω hw (gap i j)).2
  let d := fun i j t => if 0 < p t i j then |p t i j - 1| else 0
  have h₂ (i j) : Integrable (d i j) ∧ (∫ t, d i j t) ≤ √ω := by
    by_cases he : i = j
    · simp [d,p,cutArray,he]
    simpa only [d,p,cutArray,ite_eq_right he] using cutWeight_deficit hc hw (gap i j)
  have hd' (i j t) : 0 ≤ d i j t := by unfold d; split <;> simp
  obtain ⟨ai,ah⟩ := pair_envelope (w := w) hb ht (fun i j => (h₁ i j).1)
    (fun i j => (h₁ i j).2) hD.le hK.le (fun i j s => abs_nonneg _) hs
    (fun t h => ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hm t h i).1 (norm_nonneg _)),
      (bound t h).1⟩)
  obtain ⟨bi,bh⟩ := pair_envelope (w := d) hb ht (fun i j => (h₂ i j).1)
    (fun i j => (h₂ i j).2) (sqrt_nonneg _) hK.le hd' hc'
    (fun t h => ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hm t h i).1 (norm_nonneg _)),
      (bound t h).2⟩)
  refine ⟨ai,ah.trans ?_,bi,bh.trans ?_⟩
  · gcongr; exact le_max_right _ _
  · have h : 8*K ≤ 8*K*max 1 D := le_mul_of_one_le_right (by positivity) (le_max_left ..)
    gcongr

end Glass
