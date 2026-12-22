import Next.RetainedGain

open Set
namespace Glass

/-- A finite family of retained shocks. An isolated stop has zero outgoing
mass. A stop on a shock excluded from the calculation can be a distinct
vertex with the same position as another vertex. -/
structure ShockGraph (ι : Type*) where
  dst : ι → ι
  l : ι → ℝ
  t : ι → ℝ
  x : ι → ℝ
  nonneg : ∀ i, 0 ≤ l i
  later : ∀ i, 0 < l i → t i < t (dst i)

namespace ShockGraph
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def births (G : ShockGraph ι) : ℝ :=
  ∑ i, max (G.l i - inFlow G.dst G.l i) 0

noncomputable def gain (G : ShockGraph ι) (γ : ℝ) : ℝ → ℝ :=
  retainedGain γ G.dst G.x G.l

theorem births_nonneg (G : ShockGraph ι) : 0 ≤ G.births :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

end ShockGraph

/-- §4.1. The two families together satisfy a cubic bound for the
amplitude plus the variation. Their projected positions may coincide. -/
theorem retained_cubic {γ R : ℝ} (hg : 1 < γ) (hR : R ≤ 1/2)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : ShockGraph ι) (D : ShockGraph κ)
    (ha : ∀ i, 0 < A.l i → A.x (A.dst i) ≤ A.x i)
    (hd : ∀ i, 0 < D.l i → D.x i ≤ D.x (D.dst i))
    (hb : A.births + D.births ≤ R) :
    let f := fun y => A.gain γ y + D.gain γ y
    (⨆ y, ENNReal.ofReal |f y|) + eVariationOn f Set.univ ≤
      ENNReal.ofReal (16*shockCoeff γ * R^3) := by
  intro f
  have h₁ := (le_add_of_nonneg_right D.births_nonneg).trans hb
  have h₂ := (le_add_of_nonneg_left A.births_nonneg).trans hb
  have h₀ := A.births_nonneg.trans h₁
  have hpos := shockCoeff_pos hg
  have hk : 0 ≤ 4*shockCoeff γ*R^3 := by positivity
  obtain ⟨ma,va⟩ := retained_gain hg hR A.dst A.l A.t A.x A.nonneg A.later h₁ (Or.inr ha)
  obtain ⟨md,vd⟩ := retained_gain hg hR D.dst D.l D.t D.x D.nonneg D.later h₂ (Or.inl hd)
  let B := 4*shockCoeff γ*R^3
  have he : 16*shockCoeff γ * R^3 = (B+B)+(B+B) := by unfold B; ring
  rw [he,ENNReal.ofReal_add (add_nonneg hk hk) (add_nonneg hk hk)]
  apply add_le_add
  · exact iSup_le fun y => ENNReal.ofReal_le_ofReal
      ((abs_add_le _ _).trans (add_le_add (ma y) (md y)))
  rw [ENNReal.ofReal_add hk hk]
  exact (scalar_tv_add (A.gain γ) (D.gain γ) _).trans (add_le_add va vd)

end Glass

