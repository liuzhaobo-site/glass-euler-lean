import Next.AcousticNear
import Next.AcousticRep

open Set Metric
open scoped ContDiff
namespace Glass

/-- Both independent budgets use a single representative. In particular
there is no lower bound on A, even in the presence of nonzero entropy TV. -/
theorem joint_initial {γ : ℝ} {p : State} (hg : 1 < γ) (hp : Physical γ p) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {ρ A : ℝ} {f : Profile}, 0 ≤ ρ → ρ ≤ ε → 0 ≤ A →
      Near 1 p ρ f → Near 1 (soundPair γ p) A (soundPair γ ∘ f) →
      ∃ g : Profile, SliceEq 1 f g ∧ (∀ x, Physical γ (g x) ∧ ‖g x-p‖ ≤ ρ) ∧
        eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal (2*ρ) ∧
        InitialScalar (fun x => Real.log (pressure γ (g x))) (Real.log (pressure γ p))
          (min (2*A) (K*ρ)) ∧
        InitialScalar (fun x => g x 1) (p 1) (min (2*A) (K*ρ)) ∧
        InitialScalar (fun x => entropy γ (g x)) (entropy γ p) (K*ρ) := by
  obtain ⟨r,hr,hD⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  obtain ⟨η,K,hη,hK,H⟩ := initial_coordinates hg hp
  refine ⟨min r η,K,lt_min hr hη,hK,?_⟩
  intro ρ A f hρ hle ha hf hpair
  rcases hρ.eq_or_lt with e|hρ
  · subst ρ
    obtain ⟨g,he,hb,hv⟩ := small_rep le_rfl hf
    have hg' : g = fun _ => p := by
      funext x
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (hb x))
    subst g
    have hz (a : ℝ) : InitialScalar (fun _ => a) a 0 := by
      refine ⟨by simp,?_⟩
      rw [eVariationOn.constant_on (by simp [Set.Subsingleton])]
      exact bot_le
    rw [mul_zero K,min_eq_right (show 0 ≤ 2*A by positivity)]
    exact ⟨_,he,fun _ => ⟨hp,by simp⟩,hv,hz _,hz _,hz _⟩
  obtain ⟨g,he,hb,hv,hq,hw,hS⟩ := H hρ (le_min_iff.mp hle).2 hf
  obtain ⟨g',he',hb',hv',ht⟩ := acoustic_rep hg
    ((closedBall_subset_closedBall (le_min_iff.mp hle).1).trans hD)
    hρ.le he (fun x => (hb x).2) hv
  refine ⟨g',he',hb',hv',?_,?_,ht (entropy γ) _ _ (entropy_smooth hg).continuousOn
    (he.mono (fun _ h => congrArg (entropy γ) h)) hS⟩
  · let F := fun u : State => Real.log (pressure γ u)
    have hc : ContinuousOn F {u | Physical γ u} :=
      (pressure_smooth γ).continuousOn.log (fun _ h => h.2.ne')
    rcases le_total (2*A) (K*ρ) with h|h
    · rw [min_eq_left h]
      obtain ⟨r,hr,hb⟩ := near_components ha hpair 0
      exact ht F r _ hc hr hb
    · rw [min_eq_right h]
      exact ht F _ _ hc (he.mono (fun _ e => congrArg F e)) hq
  · let F : State →L[ℝ] ℝ := EuclideanSpace.proj 1
    rcases le_total (2*A) (K*ρ) with h|h
    · rw [min_eq_left h]
      obtain ⟨r,hr,hb⟩ := near_components ha hpair 1
      exact ht F r _ F.continuous.continuousOn hr hb
    · rw [min_eq_right h]
      exact ht F _ _ F.continuous.continuousOn (he.mono (fun _ e => congrArg F e)) hw

end Glass

