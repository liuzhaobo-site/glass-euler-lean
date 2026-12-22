import Radon310
import Paper.Sections.ContactLimit
import Paper.Sections.SliceLimit

/-! The essential scalar variation of the log-pressure slice is
Borel measurable on the closed time interval. No joint choice of
minimizing representatives enters the proof. -/
noncomputable section
open Set Filter MeasureTheory Glass.New12 Real
open scoped ENNReal Topology
namespace Glass.EntropyLocal12

variable {γ L T M : ℝ} {U : Path}

theorem scalar_closed {c : ℝ≥0∞} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hM : 0 ≤ M)
    (hB : ∀ n, ∀ᵐ x ∂dx L, |F n x| ≤ M)
    (hv : ∀ n, scalarTV L (F n) ≤ c)
    (ht : ∀ᵐ x ∂dx L, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    scalarTV L f ≤ c := by
  by_contra! h
  obtain ⟨v,hv₁,hv₂⟩ := exists_between h
  let P := fun x : ℝ => max (-M) (min M x)
  have hP : LipschitzWith 1 P := (LipschitzWith.id.const_min _).const_max _
  have hrep (n : ℕ) : ∃ g : ℝ → ℝ, F n =ᵐ[dx L] g ∧
      (∀ x, g x ∈ Icc (-M) M) ∧ eVariationOn g (Ioo 0 L) ≤ v := by
    obtain ⟨⟨g,hg⟩,hgv⟩ := iInf_lt_iff.mp ((hv n).trans_lt hv₁)
    refine ⟨P ∘ g,?_,fun x => ⟨le_max_left _ _,
      max_le (by linarith only [hM]) (min_le_left _ _)⟩,?_⟩
    · filter_upwards [hg,hB n] with x hx hb
      simp only [Function.comp_apply,P,← hx,min_eq_right (abs_le.mp hb).2,
        max_eq_right (abs_le.mp hb).1]
    have hle := hP.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ g (Ioo 0 L))
    rw [ENNReal.coe_one,one_mul] at hle
    exact hle.trans hgv.le
  choose G he hb hvar using hrep
  choose g _ hlim using fun x => along_limit isCompact_Icc (fun n => G n x) (fun n => hb n x)
  have he' : f =ᵐ[dx L] g := by
    filter_upwards [ht,ae_all_iff.mpr he] with x hx hx'
    exact tendsto_nhds_unique (hx.mono_left along_le)
      ((hlim x).congr' (Eventually.of_forall fun n => (hx' n).symm))
  have hi : scalarTV L f ≤ eVariationOn g (Ioo 0 L) :=
    iInf_le (fun t : {t : ℝ → ℝ // f =ᵐ[dx L] t} => eVariationOn t.val (Ioo 0 L)) ⟨g,he'⟩
  obtain ⟨n,hn⟩ := (eVariationOn.lowerSemicontinuous_aux
    (fun x _ => hlim x) (hv₂.trans_le hi)).exists
  exact hn.not_ge (hvar n)

def pressureTVAt (γ L : ℝ) (U : Path) (t : ℝ) :=
  scalarTV L (fun x => log (pressure γ (U t x)))

theorem pressureTVAt_measurable (hu : Admissible γ L T U) (hc : TimeContinuous L T U) :
    Measurable (fun t : Icc (0:ℝ) T => pressureTVAt γ L U t) := by
  obtain ⟨K,hK,hphys,hval⟩ := hu.2.1
  let E := fun u => log (pressure γ u)
  have he : ContinuousOn E K :=
    (((pressure_smooth γ).log (fun _ h => h.2.ne')).continuousOn).mono hphys
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn he
  apply measurable_of_Iic
  intro c
  apply IsClosed.measurableSet
  apply IsSeqClosed.isClosed
  intro t s ht hs
  have h₀ := hc _ s.property
  have hlim : Tendsto (fun n => (t n).val) atTop (𝓝[Icc 0 T] s.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_subtype_val.tendsto s).comp hs,
      Eventually.of_forall fun n => (t n).property⟩
  obtain ⟨σ,_,hσ⟩ := trace_subsequence (fun n => (hc _ (t n).property).1) h₀.1
    (h₀.2.comp hlim)
  have hseq := ae_all_iff.mpr fun n => hval _ (t (σ n)).property
  refine scalar_closed (F := fun n x => E (U (t (σ n)) x))
    (f := fun x => E (U s x)) (abs_nonneg M) ?_ (fun n => ht (σ n)) ?_
  · intro n
    filter_upwards [hseq] with x hx
    exact (Real.norm_eq_abs _).symm.trans_le ((hM _ (hx n)).trans (le_abs_self _))
  filter_upwards [hσ,hseq,hval _ s.property] with x hx hm hs'
  exact (he _ hs').tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hx,Eventually.of_forall hm⟩)

theorem pressureTVAt_ae (hu : Admissible γ L T U) (hc : TimeContinuous L T U) :
    AEMeasurable (pressureTVAt γ L U) (dx T) := by
  have h := aemeasurable_restrict_of_measurable_subtype (μ := volume)
    (f := pressureTVAt γ L U) measurableSet_Icc (pressureTVAt_measurable hu hc)
  exact h.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)

theorem pressureTVAt_integral (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    (hf : totalVariation γ L T U ≠ ∞) :
    Integrable (fun t => (pressureTVAt γ L U t).toReal) (dx T) ∧
    (∫ t, (pressureTVAt γ L U t).toReal ∂dx T) = (totalVariation γ L T U).toReal := by
  have h := pressureTVAt_ae hu hc
  exact ⟨integrable_toReal_of_lintegral_ne_top h hf,
    integral_toReal h (ae_lt_top' h hf)⟩

end Glass.EntropyLocal12
