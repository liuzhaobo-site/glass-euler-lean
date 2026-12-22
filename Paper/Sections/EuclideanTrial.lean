import Paper.Sections.ReverseTarget

/-! Encode the actual finite-dimensional trial domain in the Euclidean
coordinates used by ReverseData. The projection to weights and the entire
path at a fixed point are unchanged. -/
open Set Filter
open scoped Topology
namespace Glass
variable {k : ℕ} {c b γ C H : ℝ}

theorem TrialContinuous.comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : X → Path} {f : Y → X} (hu : TrialContinuous H U) (hf : Continuous f) :
    TrialContinuous H (U ∘ f) :=
  ⟨fun y => hu.1 (f y),fun y ε hε => (hf.tendsto y).eventually (hu.2 (f y) ε hε)⟩

theorem euclidean_trial {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Set V} (update : Weights k c b × K → K)
    (path : Weights k c b × K → Path)
    (h₁ : K.Nonempty) (h₂ : IsCompact K) (h₃ : Convex ℝ K)
    (hf : Continuous update) (hp : TrialContinuous H path)
    (hs : ∀ w y, update (w,y) = y →
      SliceEq 1 (path (w,y) 0) (const (reference γ)) ∧
      Budget 1 H (reference γ) (C*b) (path (w,y)) ∧
      EntropyBudget γ 1 H (reference γ) (C*b^3) (path (w,y)) ∧
      ReverseEndpoint γ C b w (path (w,y) H)) :
    ∃ d : ReverseData k c b, ReverseConditions γ C H d ∧
      ∀ U, FixedTrial d U ↔ ∃ w y, update (w,y) = y ∧ U = path (w,y) := by
  let n := Module.finrank ℝ V
  let E : V ≃L[ℝ] AuxSpace n := ContinuousLinearEquiv.ofFinrankEq
    finrank_euclideanSpace_fin.symm
  let L := E '' K
  let e : K ≃ₜ L := E.toHomeomorph.image K
  let f : Weights k c b × L → Weights k c b × K := fun z => (z.1,e.symm z.2)
  have hc : Continuous f := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
  let d : ReverseData k c b := ⟨n,L,e ∘ update ∘ f,path ∘ f⟩
  have hfix (w : Weights k c b) (y : L) :
      d.update (w,y) = y ↔ update (w,e.symm y) = e.symm y := by
    change e (update (w,e.symm y)) = y ↔ _
    exact e.toEquiv.eq_symm_apply.symm
  refine ⟨d,⟨h₁.image E,h₂.image E.continuous,h₃.linear_image E.toLinearEquiv.toLinearMap,
    e.continuous.comp (hf.comp hc),hp.comp hc,?_⟩,?_⟩
  · intro w y hy
    exact hs w (e.symm y) ((hfix w y).mp hy)
  · intro U
    constructor
    · rintro ⟨w,y,hy,hu⟩
      exact ⟨w,e.symm y,(hfix w y).mp hy,hu⟩
    · rintro ⟨w,y,hy,hu⟩
      refine ⟨w,e y,(hfix w (e y)).mpr ?_,?_⟩
      · rwa [e.symm_apply_apply]
      · change U = path (w,e.symm (e y))
        rwa [e.symm_apply_apply]

end Glass
