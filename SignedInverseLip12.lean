import SignedJacobian12
open Filter Set Metric
open scoped Topology
noncomputable section
namespace Glass.Interaction12

/-- Uniform local inverse stability for signed connecting fans over a
compact physical coordinate set. -/
theorem signed_inverse_lip {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p ∈ K, ∀ a b : ℝ × ℝ × ℝ,
      ‖a‖ ≤ δ → ‖b‖ ≤ δ → ‖a-b‖ ≤ C*‖signedFan γ p a-signedFan γ p b‖ := by
  let E := ℝ × ℝ × ℝ
  let H (x : E × E) := (x.1,signedFan γ x.1 x.2)
  let T (C : ℝ) : Set (E × E × E) := {z | 0 < C ∧ ‖z.2.1-z.2.2‖ ≤ C*‖signedFan γ z.1 z.2.1-signedFan γ z.1 z.2.2‖}
  let S := (fun p : E => (p,(0:E),(0:E))) '' K
  have hS : IsCompact S := hK.image (by fun_prop)
  have hs : S ⊆ ⋃ C : ℝ, interior (T C) := by
    rintro _ ⟨p,hp,rfl⟩
    let u : E × E := (p,0)
    have hf : ContDiff ℝ 1 (Function.uncurry (signedFan γ)) := (signedFan_reg hg).of_le (by decide)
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
      have hy : fderiv ℝ (signedFan γ p) 0 y = 0 := by
        rw [show fderiv ℝ (signedFan γ p) 0 = _ from hc.fderiv]
        exact congrArg Prod.snd he
      exact Prod.ext rfl (signedFan_injective hg p (hy.trans (map_zero _).symm))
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
    have hg' : ContDiffAt ℝ 1 g (H u) := hh.to_localInverse he one_ne_zero
    obtain ⟨L,V,hV,hL⟩ := hg'.exists_lipschitzOnWith
    refine mem_iUnion.mpr ⟨(L:ℝ)+1,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [h₁.eventually hstrict.eventually_left_inverse,h₂.eventually hstrict.eventually_left_inverse,
      (hh.continuousAt.tendsto.comp h₁).eventually hV,(hh.continuousAt.tendsto.comp h₂).eventually hV] with z hA hB hVA hVB
    change g (H (z.1,z.2.1)) = (z.1,z.2.1) at hA
    change g (H (z.1,z.2.2)) = (z.1,z.2.2) at hB
    refine ⟨by positivity,?_⟩
    have h := hL.dist_le_mul _ hVA _ hVB
    simp only [Function.comp_apply] at h
    rw [hA,hB] at h
    have h' : dist z.2.1 z.2.2 ≤ (L:ℝ)*dist (signedFan γ z.1 z.2.1) (signedFan γ z.1 z.2.2) := by
      simpa only [H,dist_prod_same_left] using h
    rw [dist_eq_norm,dist_eq_norm] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hm : Monotone T := by
    intro C D h z hz
    exact ⟨hz.1.trans_le h,hz.2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩
  have hdir : Directed (· ⊆ ·) (fun C => interior (T C)) := fun C D =>
    ⟨max C D,interior_mono (hm (le_max_left _ _)),interior_mono (hm (le_max_right _ _))⟩
  obtain ⟨C,hC⟩ := hS.elim_directed_cover _ (fun _ => isOpen_interior) hs hdir
  obtain ⟨d,hd,hd'⟩ := hS.exists_cthickening_subset_open isOpen_interior hC
  refine ⟨d,max C 1,hd,lt_max_of_lt_right one_pos,?_⟩
  intro p hp a b ha hb
  have he : (p,0,0) ∈ S := ⟨p,hp,rfl⟩
  have hdist : dist (p,a,b) (p,0,0) ≤ d := by
    rw [Prod.dist_eq]
    change max (dist p p) (dist (a,b) ((0:E),(0:E))) ≤ d
    rw [dist_self,Prod.dist_eq]
    change max 0 (max (dist a 0) (dist b 0)) ≤ d
    rw [dist_zero_right,dist_zero_right]
    exact max_le hd.le (max_le ha hb)
  exact (hm (le_max_left C 1) (interior_subset (hd' (mem_cthickening_of_dist_le _ _ _ _ he hdist)))).2
end Glass.Interaction12
