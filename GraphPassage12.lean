import GraphComplete12
import GraphRecord12
import GraphCubic12

/-! (4.7) on arbitrary fixed observation windows. Actual runs use
speed bound 2, so the normalized speed in the ledger is 2/L. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace Glass.Evolution12.Run.Graph
open New12

variable {γ L H κ A : ℝ} {Γ : ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {U : Path}

def Shot (γ H A B : ℝ) (K : Set (ℝ × ℝ × ℝ)) (Γ : ℝ → ℝ) (κ : ℝ) (U : Path) : Prop :=
  ∃ (G : FrontHistory) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (X δ C M : ℝ) (m : ℕ) (r : Run G ι γ X δ C 2 K m),
    r.total ≤ H ∧ G.Evolves γ δ M B 2 K (reference γ) U ∧ Slope G Γ κ ∧
      r.tr.order.moving r.w G.N ≤ A

theorem Shot.tracked {B : ℝ} (h : Shot γ H A B K Γ κ U) : Tracked γ H K Γ κ U := by
  obtain ⟨G,ι,fi,de,X,δ,B',C,m,r,hr,he,hf,_⟩ := h
  exact ⟨G,ι,fi,de,X,δ,B,B',C,m,r,hr,he,hf⟩

theorem Shot.gain {B : ℝ} (h : Shot γ H A B K Γ κ U)
    (hg : 1 < γ) (hL : 0 < L) (hk : 0 < κ)
    (hm : Continuous Γ) (hi : ∀ x, Γ x ∈ Icc 0 8) :
    RecordedGain γ L A 8 (2/L) B (U 0) (graphTrace Γ U) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,r,_,he,hf,ha⟩ := h
  exact recorded (r := r) hg (by norm_num) hL hk hf hm hi he ha

theorem RangeBound.limit {p : State} {ρ : ℝ} {u : ℕ → Profile} {f : Profile}
    (hi : ∀ n, RangeBound L p ρ (u n)) (hf : Integrable f (dx L))
    (ht : Tendsto (fun n => l1 L (u n) f) atTop (𝓝 0)) : RangeBound L p ρ f := by
  have hc : TendstoInMeasure (dx L) u atTop f := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
    have h := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hi' := (hi n).1.sub hf
    exact (ofReal_integral_norm_eq_lintegral_enorm hi').trans
      (eLpNorm_one_eq_lintegral_enorm hi'.aestronglyMeasurable).symm
  obtain ⟨σ,_,hσ⟩ := hc.exists_seq_tendsto_ae
  refine ⟨hf,?_⟩
  filter_upwards [hσ,ae_all_iff.mpr fun n => (hi n).2] with x hx hx'
  exact isClosed_closedBall.mem_of_tendsto hx (Eventually.of_forall fun n => hx' (σ n))

theorem passage (hg : 1 < γ) (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ {L H κ A : ℝ} {Γ : ℝ → ℝ} {U : ℕ → Path}
      {f : Profile} {B : ℕ → ℝ},
      0 < L → 0 ≤ H → H ≤ R → 0 < κ → A ≤ 1/2 →
      Continuous Γ → (∀ x, Γ x ∈ Icc 0 8) →
      (∀ n, Shot γ H A (B n) K Γ κ (U n)) →
      Integrable f (dx L) → Tendsto (fun n => l1 L (U n 0) f) atTop (𝓝 0) →
      (∀ n, 0 ≤ B n) → Tendsto B atTop (𝓝 0) →
      Tendsto (fun n : ℕ × ℕ => ∫ t in Ioo (0:ℝ) 8, l1 L (U n.1 t) (U n.2 t))
        atTop (𝓝 0) →
      ∃ g : Profile, Integrable g (dx L) ∧
        Tendsto (fun n => l1 L (graphTrace Γ (U n)) g) atTop (𝓝 0) ∧
        ∃ d : ℝ → ℝ,
          (fun z => entropy γ (g (L*z)) - entropy γ (f (L*z))) =ᵐ[dx 1] d ∧
          (⨆ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |d x|) + eVariationOn d (Ioo 0 1) ≤
            ENNReal.ofReal (16*shockCoeff γ * A^3) := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ρ,hρ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  obtain ⟨D,hD,amp⟩ := amplitude hg hK
  refine ⟨ρ/D,by positivity,?_⟩
  intro L H κ A Γ U f B hL hH hR hk hA hm hi hs hf ht hB hB' hc
  have hU (n) := (hs n).tracked
  have hu (n) (t) (h : t ∈ Icc (0:ℝ) 8) (x : ℝ) : U n t x ∈ closedBall (reference γ) ρ :=
    closedBall_subset_closedBall ((le_div_iff₀' hD).mp hR) (amp (hU n) t h x)
  have ini (n) : RangeBound L (reference γ) ρ (U n 0) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := hU n
    have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
    have hz : (0:ℝ) ∈ Icc (0:ℝ) 8 := ⟨le_rfl,by norm_num⟩
    exact ⟨eval_integrable he (show Measurable (fun _ : ℝ => (0:ℝ)) from measurable_const)
      measurable_id (ae_of_all _ fun _ => hz),ae_of_all _ (hu n 0 hz)⟩
  have fin (n) : RangeBound L (reference γ) ρ (graphTrace Γ (U n)) :=
    ⟨(hU n).integrable hm.measurable (fun x _ => hi x),
      ae_of_all _ (fun x => hu n (Γ x) (hi x) x)⟩
  obtain ⟨g,hg',ht'⟩ := trace_complete hg hK hk hH hm.measurable (fun x _ => hi x) hU hc
  exact ⟨g,hg',ht',graph_cubic hg hL hρ hb (RangeBound.limit ini hf ht)
      (RangeBound.limit fin hg' ht') ini fin ht ht' hB hB'
      (fun n => (hs n).gain hg hL hk hm hi) hA (by positivity)⟩

end Glass.Evolution12.Run.Graph
