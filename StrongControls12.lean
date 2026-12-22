import TemporalBoundary12

/-! Simultaneous space and time traces in both choices of Euler variables. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace Glass.Boundary12
variable {γ L T : ℝ} {U w : Path} {P : State → Prop}

def StrongControls (L : ℝ) (hT : 0 < T) (P : State → Prop) (U : Path) : Prop :=
  ∃ K : Set State, IsCompact K ∧ K ⊆ {u | P u} ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K) ∧
    ∃ b₀ b₁ : Icc (0:ℝ) T → State, Measurable b₀ ∧ Measurable b₁ ∧
      (∀ t, b₀ t ∈ K ∧ b₁ t ∈ K ∧
        Interior L 0 (U t.val) (b₀ t) ∧ Interior L L (U t.val) (b₁ t)) ∧
      Temporal L 0 hT U b₀ ∧ Temporal L L hT U b₁

theorem WithControls.strong (hT : 0 < T)
    (hU : AEStronglyMeasurable (fun z : ℝ × ℝ => U z.1 z.2) (volume.restrict (strip L T)))
    (h : WithControls L T P U) : StrongControls L hT P U := by
  obtain ⟨K,hK,hp,hu,b₀,b₁,h₀,h₁,h⟩ := h
  exact ⟨K,hK,hp,hu,b₀,b₁,h₀,h₁,h,
    temporal hT hU hK hu h₀ (fun t => (h t).1) (fun t => (h t).2.2.1),
    temporal hT hU hK hu h₁ (fun t => (h t).2.1) (fun t => (h t).2.2.2)⟩

theorem primitive_measurable (hg : 1 < γ)
    (hu : Admissible γ L T (fun t x => conserved γ (w t x))) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => w z.1 z.2) (volume.restrict (strip L T)) := by
  have hc (i : Fin 3) : Measurable (fun u : State => u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable
  have hp : Measurable (pressure γ) :=
    (measurable_const.div (hc 0)).mul ((hc 2).sub (((hc 1).pow_const 2).div_const 2))
  let F := fun z : ℝ × ℝ × ℝ => triple z.1 z.2.1 z.2.2
  have hF : ContDiff ℝ ∞ F := by
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd.fst
    · exact contDiff_snd.snd
  have hm : Measurable (primitive γ) :=
    hF.continuous.measurable.comp ((hc 0).prodMk ((hc 1).prodMk hp))
  refine (hm.comp_aemeasurable hu.1.aemeasurable).aestronglyMeasurable.congr ?_
  obtain ⟨K,hK,hp',hv⟩ := hu.2.1
  filter_upwards [strip_mem hu hK.measurableSet hv] with z hz
  exact primitive_conserved hg (w := w z.1 z.2) (hp' hz).1

theorem strong_budget (hL : 0 < L) (hT : 0 < T) {p : State} {ρ : ℝ}
    {f g : Profile} (ha : Admissible γ L T U)
    (hb : Budget L T p ρ U) (hi : SliceEq L (U 0) f) (hf : SliceEq L (U T) g) :
    StrongEnds L T U f g ∧ StrongControls L hT (Physical γ) U := by
  obtain ⟨he,h⟩ := budget_controls hL hT ha hb hi hf
  exact ⟨he,h.strong hT ha.1⟩

theorem strong_global (h : ExplicitGlobal)
    (hg : 1 < γ) (hL : 0 < L) {a b : State} (ha : PhysicalW a) (hb : PhysicalW b)
    (hs : entropyW γ a < entropyW γ b) {η : ℝ} (hη : 0 < η) :
    ∃ ε T : ℝ, 0 < ε ∧ ∃ hT : 0 < T, ∀ f : Profile, Near L a ε f →
    ∃ w : Path, Admissible γ L T (fun t x => conserved γ (w t x)) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, PhysicalW (w t x)) ∧
      TimeLip L T w ∧ SliceEq L (w 0) f ∧ SliceEq L (w T) (const b) ∧
      (∀ t ∈ Icc 0 T, tv L (w t) ≤ ENNReal.ofReal η) ∧
      StrongEnds L T w f (const b) ∧ StrongControls L hT PhysicalW w ∧
      TimeLip L T (fun t x => conserved γ (w t x)) ∧
      StrongEnds L T (fun t x => conserved γ (w t x)) (conserved γ ∘ f) (const (conserved γ b)) ∧
      StrongControls L hT (Physical γ) (fun t x => conserved γ (w t x)) := by
  obtain ⟨ε,T,he,hT,H⟩ := h γ L hg hL a b ha hb hs η hη
  refine ⟨ε,T,he,hT,?_⟩
  intro f hf
  obtain ⟨w,hu,hw,hl,hi,hf',hv,h₀,h₁,h₂,h₃,h₄⟩ := H f hf
  exact ⟨w,hu,hw,hl,hi,hf',hv,h₀,h₁.strong hT (primitive_measurable hg hu),
    h₂,h₃,h₄.strong hT hu.1⟩

end Glass.Boundary12
