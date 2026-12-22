import Paper.Sections.Refined

/-! §8.2. Integrate absolute allocations, first in space and then in time.
The pointwise allocation inequality is left to the interaction rules. -/
open MeasureTheory Set
namespace Glass.TrialBand

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {H V C t : ℝ} (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
  {ra : ι → ℝ → ℝ} {rd : κ → ℝ → ℝ} {rk : ν → ℝ → ℝ}

private theorem spend_integrable (ht : t ∈ Icc 0 H)
    (hi : ∀ l, IntegrableOn (ra l) (Icc 0 H)) :
    IntegrableOn (fun s => ∑ l, |ra l s|) (Icc 0 t) :=
  integrable_finsetSum _ (fun l _ => ((hi l).mono_set (Icc_subset_Icc_right ht.2)).abs)

theorem spent_bound (ha : a.Balances ra) (hd : d.Balances rd) (hk : k.Balances rk)
    (ht : t ∈ Icc 0 H)
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      (∑ l, |ra l s|) + (∑ l, |rd l s|) + (∑ l, |rk l s|) ≤
        C * (a.overlap d s + a.overlap k s + k.overlap d s)) :
    spent ra t + spent rd t + spent rk t ≤ C * (a.cross d t + a.cross k t + k.cross d t) := by
  have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have ia := spend_integrable ht ha.1
  have id' := spend_integrable ht hd.1
  have ik := spend_integrable ht hk.1
  have iad := (a.overlap_integrable d).mono_set hsub
  have iak := (a.overlap_integrable k).mono_set hsub
  have ikd := (k.overlap_integrable d).mono_set hsub
  have h := integral_mono_ae ((ia.add id').add ik)
    (((iad.add iak).add ikd).const_mul C) hb
  rw [integral_add' (ia.add id') ik, integral_add' ia id',
      integral_finsetSum _ (fun l _ => ((ha.1 l).mono_set hsub).abs),
      integral_finsetSum _ (fun l _ => ((hd.1 l).mono_set hsub).abs),
      integral_finsetSum _ (fun l _ => ((hk.1 l).mono_set hsub).abs),
      integral_const_mul, integral_add' (iad.add iak) ikd, integral_add' iad iak] at h
  exact h

theorem trial_mass_of_rates (ha : a.Balances ra) (hd : d.Balances rd) (hk : k.Balances rk)
    (hV : 0 < V) (hC : 0 ≤ C) (hsmall : 24*C*V < 1)
    (h₀ : a.total 0 + d.total 0 + k.total 0 ≤ V)
    (hb : ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ 2*V →
      ∀ᵐ s ∂volume.restrict (Icc 0 t),
        (∑ l, |ra l s|) + (∑ l, |rd l s|) + (∑ l, |rk l s|) ≤
          C * (a.overlap d s + a.overlap k s + k.overlap d s)) :
    ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ V + 24*C*V^2 :=
  trial_mass a d k ha hd hk hV hC hsmall h₀
    (fun t ht hm => spent_bound a d k ha hd hk ht (hb t ht hm))

theorem space_abs_sum {f : ι → ℝ → ℝ} (hi : ∀ l, Integrable (f l)) :
    (∑ l, |∫ x, f l x|) ≤ ∫ x, ∑ l, |f l x| := by
  rw [integral_finsetSum _ (fun l _ => (hi l).abs)]
  refine Finset.sum_le_sum fun l _ => ?_
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f l) (μ := volume)

private theorem overlap_space {i j : SpeedBand} (F : TrialBand ι i H)
    (G : TrialBand κ j H) (s : ℝ) :
    Integrable (fun x => bandDensity F.X F.m F.φ s x * bandDensity G.X G.m G.φ s x) := by
  have hF : Continuous (bandDensity F.X F.m F.φ s) :=
    continuous_finsetSum _ (fun l _ => continuous_const.mul
      ((F.shape l).comp (continuous_id.sub continuous_const)))
  have hG : Continuous (bandDensity G.X G.m G.φ s) :=
    continuous_finsetSum _ (fun l _ => continuous_const.mul
      ((G.shape l).comp (continuous_id.sub continuous_const)))
  apply (hF.mul hG).integrable_of_hasCompactSupport
  let S := ⋃ l, (fun y => F.X l s + y) '' tsupport (F.φ l)
  have hc : IsCompact S := isCompact_iUnion fun l =>
    (F.compact l).image (continuous_const.add continuous_id)
  refine HasCompactSupport.of_support_subset_isCompact hc ?_
  intro x hx
  by_contra h
  have hz (l : ι) : F.φ l (x - F.X l s) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun he => h (mem_iUnion.mpr ⟨l, x - F.X l s, he, add_sub_cancel _ _⟩)
  apply hx
  simp only [Pi.mul_apply, bandDensity, hz, mul_zero, Finset.sum_const_zero, zero_mul]

theorem spatial_spend (s : ℝ) {fa : ι → ℝ → ℝ} {fd : κ → ℝ → ℝ} {fk : ν → ℝ → ℝ}
    (ha : ∀ l, Integrable (fa l)) (hd : ∀ l, Integrable (fd l)) (hk : ∀ l, Integrable (fk l))
    (hb : ∀ᵐ x, (∑ l, |fa l x|) + (∑ l, |fd l x|) + (∑ l, |fk l x|) ≤ C *
      (bandDensity a.X a.m a.φ s x * bandDensity d.X d.m d.φ s x +
       bandDensity a.X a.m a.φ s x * bandDensity k.X k.m k.φ s x +
       bandDensity k.X k.m k.φ s x * bandDensity d.X d.m d.φ s x)) :
    (∑ l, |∫ x, fa l x|) + (∑ l, |∫ x, fd l x|) + (∑ l, |∫ x, fk l x|) ≤
      C * (a.overlap d s + a.overlap k s + k.overlap d s) := by
  have ia := integrable_finsetSum Finset.univ (fun l _ => (ha l).abs)
  have id' := integrable_finsetSum Finset.univ (fun l _ => (hd l).abs)
  have ik := integrable_finsetSum Finset.univ (fun l _ => (hk l).abs)
  have iad := overlap_space a d s
  have iak := overlap_space a k s
  have ikd := overlap_space k d s
  have h := integral_mono_ae ((ia.add id').add ik)
    (((iad.add iak).add ikd).const_mul C) hb
  rw [integral_add' (ia.add id') ik, integral_add' ia id',
      integral_const_mul, integral_add' (iad.add iak) ikd, integral_add' iad iak] at h
  exact (add_le_add (add_le_add (space_abs_sum ha) (space_abs_sum hd))
    (space_abs_sum hk)).trans h

theorem trial_mass_of_allocations {fa : ι → ℝ → ℝ → ℝ} {fd : κ → ℝ → ℝ → ℝ}
    {fk : ν → ℝ → ℝ → ℝ}
    (ha : a.Balances (fun l s => ∫ x, fa l s x))
    (hd : d.Balances (fun l s => ∫ x, fd l s x))
    (hk : k.Balances (fun l s => ∫ x, fk l s x))
    (hV : 0 < V) (hC : 0 ≤ C) (hsmall : 24*C*V < 1)
    (h₀ : a.total 0 + d.total 0 + k.total 0 ≤ V)
    (hb : ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ 2*V →
      ∀ᵐ s ∂volume.restrict (Icc 0 t), (∀ l, Integrable (fa l s)) ∧
        (∀ l, Integrable (fd l s)) ∧ (∀ l, Integrable (fk l s)) ∧
        ∀ᵐ x, (∑ l, |fa l s x|) + (∑ l, |fd l s x|) + (∑ l, |fk l s x|) ≤ C *
          (bandDensity a.X a.m a.φ s x * bandDensity d.X d.m d.φ s x +
           bandDensity a.X a.m a.φ s x * bandDensity k.X k.m k.φ s x +
           bandDensity k.X k.m k.φ s x * bandDensity d.X d.m d.φ s x)) :
    ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ V + 24*C*V^2 := by
  apply trial_mass_of_rates a d k ha hd hk hV hC hsmall h₀
  intro t ht hm
  filter_upwards [hb t ht hm] with s hs
  exact spatial_spend a d k s (fa := fun l => fa l s) (fd := fun l => fd l s)
    (fk := fun l => fk l s) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

end Glass.TrialBand
