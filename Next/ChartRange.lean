import Next.ChartInvariant

noncomputable section
open Real Set
namespace Glass.Tilt

def chartRange (γ d r : ℝ) (g : State → State) (S : ℝ → ℝ)
    (I : Set ℝ) (B : Set State) (i : Bool) : Set Args :=
  (fun u : ℝ × State => chartArgs γ g i u.1 u.2) ''
    {u ∈ {u ∈ I ×ˢ B | entropy γ (g u.2) = S u.1} |
      1/EulerSound γ (g u.2) ≤ d-2*(d-r)}

variable {γ d r : ℝ} {g : State → State} {S : ℝ → ℝ}
  {I : Set ℝ} {B A : Set State}

theorem chartRange_compact (hg : 1 < γ) (hI : IsCompact I) (hB : IsCompact B)
    (hs : Continuous S) (hr : ∀ y ∈ B, Physical γ (g y) ∧ ContDiffAt ℝ 1 g y)
    (i : Bool) : IsCompact (chartRange γ d r g S I B i) := by
  let C := I ×ˢ B
  let D := {u ∈ C | entropy γ (g u.2) = S u.1}
  have hC : IsCompact C := hI.prod hB
  have he : ContinuousOn (fun u : ℝ × State => entropy γ (g u.2)) C := by
    intro u hu
    obtain ⟨hp,hd⟩ := hr u.2 hu.2
    exact (((entropy_smooth hg).contDiffAt ((physical_open hg).mem_nhds hp)).continuousAt.comp (f := fun x : ℝ × State => g x.2)
      (hd.continuousAt.comp continuousAt_snd)).continuousWithinAt
  have hD : IsCompact D := hC.of_isClosed_subset
    (hC.isClosed.isClosed_eq he (hs.comp continuous_fst).continuousOn) (fun _ h => h.1)
  have hc : ContinuousOn (fun u : ℝ × State => 1/EulerSound γ (g u.2)) D := by
    intro u hu
    obtain ⟨hp,hd⟩ := hr u.2 hu.1.2
    have h₁ : ContinuousAt (fun x : ℝ × State => g x.2) u :=
      hd.continuousAt.comp continuousAt_snd
    have h₂ : ContinuousAt (fun x : ℝ × State => pressure γ (g x.2)) u :=
      ((pressure_smooth γ).contDiffAt ((physical_open hg).mem_nhds hp)).continuousAt.comp (f := fun x : ℝ × State => g x.2) h₁
    have h₃ : ContinuousAt (fun x : ℝ × State => g x.2 0) u :=
      (EuclideanSpace.proj 0 : State →L[ℝ] ℝ).continuous.continuousAt.comp h₁
    have h₄ : 0 < EulerSound γ (g u.2) := by
      rw [eulerSound_eq_acoustic hg hp]
      exact acousticC_pos hg _ _
    have h₅ : ContinuousAt (fun x : ℝ × State => EulerSound γ (g x.2)) u :=
      ((continuousAt_const.mul h₂).div h₃ hp.1.ne').sqrt
    exact (continuousAt_const.div h₅ h₄.ne').continuousWithinAt
  have hk := hD.of_isClosed_subset (hD.isClosed.isClosed_le hc
    (continuousOn_const (c := d-2*(d-r)))) (fun _ h => h.1)
  apply hk.image_of_continuousOn
  intro u hu
  obtain ⟨hp,hd⟩ := hr u.2 hu.1.1.2
  have h (j : Bool) : ContinuousAt (fun x : ℝ × State => chartInv γ g j x.2) u :=
    (chartInv_reg hg hp hd j).continuousAt.comp continuousAt_snd
  exact (continuousAt_fst.prodMk ((h i).prodMk (h (!i)))).continuousWithinAt

theorem chartRange_safe (hg : 1 < γ) (hk : r < d)
    (hr : ∀ y ∈ B, Physical γ (g y) ∧ g y ∈ A) (i : Bool) :
    ∀ p ∈ chartRange γ d r g S I B i, restartSafe γ d r S A i p := by
  rintro _ ⟨u,⟨⟨hu,hs⟩,hc⟩,rfl⟩
  exact chart_safe hg hk (hr _ hu.2).1 (hr _ hu.2).2 hs hc i

end Glass.Tilt

