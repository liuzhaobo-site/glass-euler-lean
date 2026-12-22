import Paper.Sections.TrialDefect
import Paper.Sections.StripParts
import Paper.Sections.ReverseEstimates

/-! §9.3. Distributional equation on an open strip. No temporal boundary
impulses are added at a finite cut or launch when Z is absolutely continuous. -/
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V J : ℝ} {p : State} {U : Path} {ι : Type} [Fintype ι]
    {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ} {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}

theorem trial_weak_defect (hg : 1 < γ) (hH : 0 ≤ H)
    (sys : TrialSystem γ H V J p U A q c R)
    (ha : ∀ᵐ x ∂dx 1, AbsolutelyContinuousOnInterval (fun t => trialZ γ U t x) 0 H)
    (i : Fin 3) {φ : Test} (hp : IsTestC1 1 H φ)
    (hf : IntegrableOn (fun z => U z.1 z.2 i) (strip 1 H))
    (hg' : IntegrableOn (fun z => flux γ (U z.1 z.2) i) (strip 1 H))
    (hr : IntegrableOn (fun z => trialDefect γ U q c R z i) (strip 1 H))
    (hs : IntegrableOn (fun z => deriv (fun y => flux γ (U z.1 y) i) z.2) (strip 1 H)) :
    weak 1 H U (fun u => u i) (fun u => -(flux γ u i)) φ =
      -(∫ z in strip 1 H, trialDefect γ U q c R z i * φ z) := by
  let F := fun z : ℝ × ℝ => U z.1 z.2 i
  let G := fun z : ℝ × ℝ => flux γ (U z.1 z.2) i
  let S := fun z : ℝ × ℝ => deriv (fun y => flux γ (U z.1 y) i) z.2
  let D := fun z => trialDefect γ U q c R z i
  let l : State →L[ℝ] ℝ := EuclideanSpace.proj i
  have ht : ∀ᵐ x ∂dx 1, AbsolutelyContinuousOnInterval (fun t => F (t,x)) 0 H ∧
      ∀ᵐ t ∂dx H, deriv (fun u => F (u,x)) t = (D+S) (t,x) := by
    filter_upwards [ha] with x hx
    have hu := state_inverse_ac (u := fun t => U t x) hg
      (fun t h => sys.physical t (by rwa [uIcc_of_le hH] at h) x) hx
    refine ⟨l.lipschitzWith.comp_absolutelyContinuousOnInterval hu,?_⟩
    unfold dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hx.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hd
    rw [uIcc_of_le hH] at hd
    exact sub_eq_iff_eq_add.mp (trial_point_defect hg sys ht (hd (Ioo_subset_Icc_self ht)) i)
  have hx : ∀ᵐ t ∂dx H, AbsolutelyContinuousOnInterval (fun x => G (t,x)) 0 1 ∧
      ∀ᵐ x ∂dx 1, deriv (fun y => G (t,y)) x = S (t,x) := by
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht'
    have hc := trial_flux_contDiff hg sys (Ioo_subset_Icc_self ht')
    exact ⟨(l.contDiff.comp hc).contDiffOn.absolutelyContinuousOnInterval,
      Eventually.of_forall fun _ => rfl⟩
  have h := strip_parts (F := F) (G := G) (R := D+S) (S := S) zero_le_one hH hp
    hf hg' (hr.add hs) hs ht hx
  simpa only [weak,F,G,D,Pi.add_apply,neg_mul,sub_eq_add_neg,add_mul,add_neg_cancel_right] using h

end Glass
