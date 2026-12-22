import Next.FanInverse
open Filter Set Metric
open scoped Topology
noncomputable section
namespace Glass.Interaction12

/-- The family of local Riemann inverses is uniformly injective on a
small strength ball over a compact set of states. -/
theorem fan_local_injective {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ a b : ℝ × ℝ × ℝ,
      ‖a‖ ≤ δ → ‖b‖ ≤ δ → fanEnd γ p a = fanEnd γ p b → a = b := by
  let E := ℝ × ℝ × ℝ
  let H (x : E × E) := (x.1,fanEnd γ x.1 x.2)
  let T : Set (E × E × E) := {z | fanEnd γ z.1 z.2.1 = fanEnd γ z.1 z.2.2 → z.2.1 = z.2.2}
  let S := (fun p : E => (p,(0:E),(0:E))) '' K
  have hS : IsCompact S := hK.image (by fun_prop)
  have hs : S ⊆ interior T := by
    rintro _ ⟨p,hp,rfl⟩
    let u : E × E := (p,0)
    have hf : ContDiff ℝ 1 (Function.uncurry (fanEnd γ)) := (fanEnd_smooth hg).of_le (by decide)
    have hh : ContDiffAt ℝ 1 H u := contDiffAt_fst.prodMk hf.contDiffAt
    have hd := (hf.differentiable one_ne_zero u).hasFDerivAt
    have hj : Function.Injective (fderiv ℝ H u) := by
      have hD := (hasFDerivAt_fst (𝕜 := ℝ) (p := u)).prodMk hd
      rw [show fderiv ℝ H u = _ from hD.fderiv]
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨x,y⟩ he
      have hx : x = 0 := congrArg Prod.fst he
      subst x
      have hJ := (hasFDerivAt_const (𝕜 := ℝ) p (0 : E)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : E))
      have hc := hd.comp (0:E) hJ
      have hy : fderiv ℝ (fanEnd γ p) 0 y = 0 := by
        rw [show fderiv ℝ (fanEnd γ p) 0 = _ from hc.fderiv]
        exact congrArg Prod.snd he
      exact Prod.ext rfl (fanEnd_injective hg p (hy.trans (map_zero _).symm))
    let e : (E × E) ≃L[ℝ] (E × E) :=
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ H u).toLinearMap hj).toContinuousLinearEquiv
    have he : HasFDerivAt H (e : (E × E) →L[ℝ] (E × E)) u :=
      (hh.differentiableAt one_ne_zero).hasFDerivAt
    have hstrict := hh.hasStrictFDerivAt' he one_ne_zero
    let g := hh.localInverse he one_ne_zero
    have h₁ : Tendsto (fun z : E × E × E => (z.1,z.2.1)) (𝓝 (p,0,0)) (𝓝 u) :=
      (continuous_fst.prodMk continuous_snd.fst).continuousAt
    have h₂ : Tendsto (fun z : E × E × E => (z.1,z.2.2)) (𝓝 (p,0,0)) (𝓝 u) :=
      (continuous_fst.prodMk continuous_snd.snd).continuousAt
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h₁.eventually hstrict.eventually_left_inverse,h₂.eventually hstrict.eventually_left_inverse] with z hA hB
    change g (H (z.1,z.2.1)) = (z.1,z.2.1) at hA
    change g (H (z.1,z.2.2)) = (z.1,z.2.2) at hB
    intro hz
    have hEq : H (z.1,z.2.1) = H (z.1,z.2.2) := Prod.ext rfl hz
    rw [hEq,hB] at hA
    exact (congrArg Prod.snd hA).symm
  obtain ⟨d,hd,hd'⟩ := hS.exists_cthickening_subset_open isOpen_interior hs
  refine ⟨d,hd,?_⟩
  intro p hp a b ha hb
  have he : (p,0,0) ∈ S := ⟨p,hp,rfl⟩
  have hdist : dist (p,a,b) (p,0,0) ≤ d := by
    rw [Prod.dist_eq]
    change max (dist p p) (dist (a,b) ((0:E),(0:E))) ≤ d
    rw [dist_self,Prod.dist_eq]
    change max 0 (max (dist a 0) (dist b 0)) ≤ d
    rw [dist_zero_right,dist_zero_right]
    exact max_le hd.le (max_le ha hb)
  exact interior_subset (hd' (mem_cthickening_of_dist_le _ _ _ _ he hdist))
end Glass.Interaction12
