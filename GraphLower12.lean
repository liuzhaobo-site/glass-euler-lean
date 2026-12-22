import GraphPassage12

/-! Lower semicontinuity on a general observation interval. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace Glass.Evolution12.Run.Graph
open New12
variable {γ L : ℝ} {p : State} {u : Profile}

abbrev Pair := EuclideanSpace ℝ (Fin 2)

def Amount (L : ℝ) (f : ℝ → Pair) (M : ℝ) :=
  (⨆ x ∈ Icc (0:ℝ) L, ENNReal.ofReal ‖f x‖) + eVariationOn f (Icc 0 L)
    ≤ ENNReal.ofReal M

theorem lower_acoustic (hg' : 1 < γ) {F' : ℕ → Profile} {M : ℝ}
    (hi : ∀ n, Integrable (F' n) (dx L)) (hu : Integrable u (dx L))
    (hp : ∀ᵐ x ∂dx L, Physical γ (u x))
    (ht : Tendsto (fun n => l1 L (F' n) u) atTop (𝓝 0))
    (hb : ∀ n, Amount L (fun x => p2 γ (F' n x) - p2 γ p) M) :
    ∃ g : ℝ → Pair, (fun x => p2 γ (u x) - p2 γ p) =ᵐ[dx L] g ∧ Amount L g M := by
  have hm : TendstoInMeasure (dx L) F' atTop u := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
    have h := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    exact (ofReal_integral_norm_eq_lintegral_enorm ((hi n).sub hu)).trans
      (eLpNorm_one_eq_lintegral_enorm ((hi n).sub hu).aestronglyMeasurable).symm
  obtain ⟨σ,_,hs⟩ := hm.exists_seq_tendsto_ae
  let f := fun n x => p2 γ (F' n x) - p2 γ p
  have hσ : ∀ᵐ x ∂dx L, Tendsto (fun n => f (σ n) x) atTop (𝓝 (p2 γ (u x) - p2 γ p)) := by
    filter_upwards [hs,hp] with x hx hx'
    have hp' : ContinuousAt (p2 γ) (u x) := by
      have hw : ContinuousAt (pressure γ) (u x) :=
        (pressure_smooth γ).continuousOn.continuousAt ((physical_open hg').mem_nhds hx')
      exact acousticPair.continuous.continuousAt.comp
        ((hw.log hx'.2.ne').prodMk_nhds (show ContinuousAt (fun v : State => v 1) (u x)
          by fun_prop))
    exact (hp'.tendsto.comp hx).sub_const _
  let F := fun n => f (σ n)
  let I := Icc (0:ℝ) L
  let b := fun n => ((⨆ x ∈ I, ENNReal.ofReal ‖F n x‖),eVariationOn (F n) I)
  have hb' (n) : (b n).1 + (b n).2 ≤ ENNReal.ofReal M := hb (σ n)
  obtain ⟨c,_,hc⟩ := along_limit isCompact_univ b (fun _ => mem_univ _)
  have hsum : c.1 + c.2 ≤ ENNReal.ofReal M :=
    le_of_tendsto (hc.fst_nhds.add hc.snd_nhds) (Eventually.of_forall hb')
  have hle (x) (hx : x ∈ I) (n) : ENNReal.ofReal ‖F n x‖ ≤ (b n).1 :=
    le_iSup₂_of_le x hx le_rfl
  have hmem (x) (hx : x ∈ I) (n) :
      F n x ∈ closedBall (0:Pair) (ENNReal.ofReal M).toReal := by
    rw [mem_closedBall,dist_zero_right]
    have h := (hle x hx n).trans ((le_add_right le_rfl).trans (hb' n))
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  choose! g _ hg using fun x hx =>
    along_limit (isCompact_closedBall (0:Pair) (ENNReal.ofReal M).toReal)
      (fun n => F n x) (hmem x hx)
  refine ⟨g,?_,le_trans (add_le_add ?_ ?_) hsum⟩
  · filter_upwards [hσ,show ∀ᵐ x ∂dx L, x ∈ Ioo 0 L from ae_restrict_mem measurableSet_Ioo] with x ht' hx
    exact tendsto_nhds_unique (ht'.mono_left along_le) (hg x (Ioo_subset_Icc_self hx))
  · refine iSup_le fun x => iSup_le fun hx => ?_
    exact le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal (hg x hx).norm) hc.fst_nhds
      (Eventually.of_forall (hle x hx))
  · by_contra! h
    obtain ⟨a,ha,ha'⟩ := exists_between h
    obtain ⟨n,hn,hn'⟩ := ((eVariationOn.lowerSemicontinuous_aux (F := F) hg ha').and
      (hc.snd_nhds.eventually (gt_mem_nhds ha))).exists
    exact hn.not_ge (le_of_lt hn')

end Glass.Evolution12.Run.Graph
