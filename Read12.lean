import Fixed12
import Next.ReverseSampler

open Set Metric Real MeasureTheory
namespace Glass.Fixed12
variable {γ : ℝ}

theorem read_terminal (hg : 1 < γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {X : Type*} [TopologicalSpace X]
      {n : ℕ} {T : ℝ} {U : X → Path}, 0 < n → 0 ≤ T → TrialContinuous T U →
      ∃ out : X → CellMeans n, Continuous out ∧
        ∀ x, Near 1 (reference γ) r (U x T) →
          out x = midSamples n (entropy γ ∘ U x T) := by
  obtain ⟨r,hr,E,K,hE,hread⟩ := entropy_extension hg
  refine ⟨r,hr,?_⟩
  intro X _ n T U hn hT h
  refine ⟨_,trial_samples_continuous h hT hn hE,?_⟩
  intro x hx
  funext i
  unfold midSamples midMean
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (midCell_subset (by omega : 2 ≤ n+1) i.isLt) (hread (U x T) hx))

/-- The radius is selected before the trial spaces, mesh or any path. -/
theorem match_paths (hg : 1 < γ) : ∃ r : ℝ, 0 < r ∧
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}
    {E : Type*} [NormedAddCommGroup E]
    {n k j : ℕ} {c b C D T H : ℝ}
    (_ : IsCompact K) (_ : Convex ℝ K) (_ : K.Nonempty)
    (_ : 0 < n) (_ : 0 < k) (_ : 0 < j)
    (_ : 0 < b) (_ : b ≤ c) (_ : c ≤ 1/2)
    (_ : 0 ≤ C) (_ : 0 ≤ D) (_ : (2*C)*(3+D)*√c < shockCoeff γ / 4)
    (u : trialDomain n (√c*b) K → Fin (n+1) → E)
    (F R : trialDomain n (√c*b) K → Path)
    (move : trialDomain n (√c*b) K → K)
    (_ : 0 ≤ T) (_ : 0 ≤ H) (_ : TrialContinuous T F) (_ : TrialContinuous H R)
    (_ : Continuous move),
    (∀ x, move x = (⟨x.val.2,x.property.2⟩ : K) →
      Near 1 (reference γ) r (F x T) ∧ Near 1 (reference γ) r (R x H)) →
    (∀ x, move x = (⟨x.val.2,x.property.2⟩ : K) →
      ∃ (p m : Fin j → Strengths n) (W : ℝ), W ≤ D*j*b^3 ∧
        (∀ t, (∑ i, |p t i - deriv (jump γ) b * max (x.val.1 i) 0|) ≤ C*c*b^3) ∧
        (∀ t, (∑ i : Fin n, |m t i - deriv (jump γ) b * max (-x.val.1 i.rev) 0|) ≤ C*c*b^3) ∧
        ‖adjacent (midSamples n (entropy γ ∘ F x T)) - ∑ i, signed (p i) (m i)‖ ≤ C*(c*j*b^3 + b^2*W)) →
    (∀ x, move x = (⟨x.val.2,x.property.2⟩ : K) →
      ∃ S : ℝ → ℝ, midSamples n (entropy γ ∘ R x H) = midSamples n S ∧ Differentiable ℝ S ∧ Antitone S ∧
        eVariationOn S univ ≤ ENNReal.ofReal (C*b^6) ∧
        ∀ r : Fin (10*(n+1)*k), ∀ z ∈ meshCell n k r.val, z ∈ Ioo 0 1 →
          meshWeights k c b (meanJumps (u x)) r / meshWidth n k ≤ -deriv S z) →
    ∃ x, move x = (⟨x.val.2,x.property.2⟩ : K) ∧
      adjacent (midSamples n (entropy γ ∘ R x H)) = adjacent (midSamples n (entropy γ ∘ F x T)) ∧
      (∃ z : ℝ, ∀ i, midSamples n (entropy γ ∘ R x H) i = midSamples n (entropy γ ∘ F x T) i + z) ∧
      ‖adjacent (midSamples n (entropy γ ∘ F x T))‖ ≤ C*b^6 ∧
      ∀ i, ‖meanJumps (u x) i‖ / (c*b) ≤ -adjacent (midSamples n (entropy γ ∘ F x T)) i := by

  obtain ⟨r,hr,hread⟩ := read_terminal hg
  refine ⟨r,hr,?_⟩
  intro V _ _ K E _ n k j c b C D T H hK hv hne hn hk hj hb hbc hc hC hD hcut u F R move hT hH hf hrv hm hnear he hs
  obtain ⟨out,ho,hou⟩ := hread hn hT hf
  obtain ⟨star,hstar,hst⟩ := hread hn hH hrv
  have he' := fun x hx => he x hx
  have hs' := fun x hx => hs x hx
  obtain ⟨x,hx,hx'⟩ := match_grid hK hv hne hn hk hj hg hb hbc hc hC hD hcut u out star move
    ho hstar hm (fun x hx => by rw [hou x (hnear x hx).1]; exact he' x hx)
    (fun x hx => by rw [hst x (hnear x hx).2]; exact hs' x hx)
  rw [hou x (hnear x hx).1,hst x (hnear x hx).2] at hx'
  exact ⟨x,hx,hx'⟩

end Glass.Fixed12
