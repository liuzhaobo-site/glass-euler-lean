import Next.ActiveGaps
import Next.PairRateContinuous
import Next.PairRateBound
import Next.PointMeasurable
import Next.RateIntegral
import Next.CellBounds

/-! §8.4. Reduction of the two integral regularity requirements to
estimates for the three explicit rows before spatial integration. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {σ : Order H N n}
    {H₀ : ℝ → ℝ} {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

variable {γ M B R δ C : ℝ} {φ : ℝ → ℝ} {hN : 0 < N}

abbrev StepInput (c b : ℝ) (σ : Order H N n) :=
  (Branch c b σ × ℝ) × LaunchWeights N (TrialLabels H N n)

def validInputs (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (M B R c b : ℝ) (σ : Order H N n) (j : LaunchBatch H N)
    (P : CutPattern (count H N n)) : Set (StepInput c b σ) :=
  {q | q.1 ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) (leftStart σ) P ∧
    ∃ y ∈ massRegion γ M B R H N n, q.2 = atLaunch H₀ hw j y}

structure ArrayBounds (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (f : CellPairField c b σ) (M B R : ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  bound : ∀ j P, ∀ q ∈ validInputs γ H₀ hw M B R c b σ j P,
    ∀ v ∈ massRegion γ M B R H N n, ∀ d z,
    PairsClose (f j P q.1.1 q.2 q.1.2 v d z) CellPairs.zero L
  change : ∀ j P, ∀ q ∈ validInputs γ H₀ hw M B R c b σ j P,
    ∀ v ∈ massRegion γ M B R H N n, ∀ u ∈ massRegion γ M B R H N n, ∀ d z,
    PairsClose (f j P q.1.1 q.2 q.1.2 v d z) (f j P q.1.1 q.2 q.1.2 u d z) (L * dist v u)
  continuous : ∀ j P, ∀ v ∈ massRegion γ M B R H N n, ∀ d z,
    PairsContinuousOn (fun q : StepInput c b σ => f j P q.1.1 q.2 q.1.2 v d z)
      (validInputs γ H₀ hw M B R c b σ j P)

theorem actual_rate_meas (hr : SliceRange γ (reference γ) R δ C) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (hw' : 0 < meshWidth 0 N) (hB : B ≤ δ)
    (j : LaunchBatch H N) (P : CutPattern (count H N n)) (p : Branch c b σ)
    (y : LaunchWeights N (TrialLabels H N n)) (t : ℝ)
    (v : EState H N n) (hv : v ∈ massRegion γ M B R H N n) (i : FieldLabel H N n) :
    AEStronglyMeasurable (fun z => (actualBook γ H₀ φ c b σ hN j P p y t v z).rate i)
      volume := by
  have ha := (hr.estimates hc hφ hw' (leftStart σ p) (meshCenter N)
    (principalSet H N n) t v B hv.2.1 hB hv.2.2).2.2.2
  exact (actual_rate_measurable γ H₀ φ c b σ hN j P p y t v hφ.smooth.continuous
    (continuous_iff_continuousAt.mpr fun z => (ha.slice.1 z).continuousAt) i).aestronglyMeasurable

theorem rate_integrable_of_bound {f : ℝ → ℝ} {K : ℝ}
    (hm : AEStronglyMeasurable f volume) (hb : ∀ z, |f z| ≤ K)
    (hz : ∀ z ∉ cellUnion N, f z = 0) : Integrable f := by
  have hc := cellUnion_compact N
  have hi : IntegrableOn (fun _ => K) (cellUnion N) := integrableOn_const hc.measure_lt_top.ne
  apply (hi.integrable_indicator hc.measurableSet).mono' hm
  refine ae_of_all _ fun z => ?_
  by_cases h : z ∈ cellUnion N
  · rw [indicator_of_mem h,Real.norm_eq_abs]
    exact hb z
  · simp [indicator_of_notMem h,hz z h]

theorem ArrayBounds.at_space {L : ℝ} {f : CellPairField c b σ}
    (ha : ArrayBounds γ H₀ hw f M B R L) (hN : 0 < N)
    (j : LaunchBatch H N) (P : CutPattern (count H N n))
    (v : EState H N n) (hv : v ∈ massRegion γ M B R H N n)
    (z : ℝ) (i : FieldLabel H N n) :
    ContinuousOn (fun q : StepInput c b σ => (pairBook hN f j P q.1.1 q.2 q.1.2 v z).rate i)
      (validInputs γ H₀ hw M B R c b σ j P) := by
  refine pairBook_continuousOn (X := StepInput c b σ)
    (s := validInputs γ H₀ hw M B R c b σ j P) hN f j P
    (fun q => q.1.1) Prod.snd (fun q => q.1.2) (fun _ => v) z ?_ ?_
    (fun d => ha.continuous j P v hv d z) i
  · exact fun d a => ((continuous_apply a).comp
      ((continuous_apply d).comp continuous_snd)).continuousOn
  · intro q hq
    have ht := active_time (p := q.1.1) (t := q.1.2) hq.1
    exact ⟨(launchTime_mem hw.1 j).1.trans ht.1,ht.2.trans (launchEnd_spec hw.1 j).2.2⟩

theorem ArrayBounds.cells {L : ℝ}
    (ha : ArrayBounds γ H₀ hw (actualPairs γ H₀ φ c b σ) M B R L)
    (hr : SliceRange γ (reference γ) R δ C) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (hB : B ≤ δ)
    (hin : InwardRegion (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ
      (actualBook γ H₀ φ c b σ hN)))) (initialState γ σ) (massRegion γ M B R H N n)) :
    ∃ K, CellBounds γ H₀ φ hw (actualBook γ H₀ φ c b σ hN) K M B R := by
  obtain ⟨D,hD,hbound⟩ := pairBook_bound H N n
  obtain ⟨J,hJ,hchange⟩ := pairBook_change H N n
  let f := actualPairs γ H₀ φ c b σ
  let G := pairBook hN f
  let S := massRegion γ M B R H N n
  have hL := ha.nonneg
  have hb (j P) (q : StepInput c b σ) (hq : q ∈ validInputs γ H₀ hw M B R c b σ j P)
      (v) (hv : v ∈ S) (z i) :
      |(G j P q.1.1 q.2 q.1.2 v z).rate i| ≤ D*L := by
    refine hbound hN f j P q.1.1 q.2 q.1.2 v z ?_ L hL (fun d => ha.bound j P q hq v hv d z) i
    obtain ⟨u,_,he⟩ := hq.2
    rw [he]
    exact atLaunch_abs hc hf j u
  refine ⟨⟨J * L * volume.real (cellUnion N),by positivity⟩,?_,?_,hin⟩
  · intro j P p u hu t ht
    let y := atLaunch H₀ hw j u
    have hq : ((p,t),y) ∈ validInputs γ H₀ hw M B R c b σ j P := ⟨ht,u,hu,rfl⟩
    apply rate_integral_lip (F := fun v z => (G j P p y t v z).rate) (N := N)
      (mul_nonneg hJ hL)
    · intro v hv i
      exact rate_integrable_of_bound (actual_rate_meas hr hc hφ hw.1 hB j P p y t v hv i)
        (fun z => hb j P _ hq v hv z i) (fun _ hz => off_cellUnion hN f j P p y t v hz i)
    · exact fun v _ _ hz => off_cellUnion hN f j P p y t v hz
    · intro v hv v' hv' z i
      rw [mul_assoc]
      exact hchange hN f f j P p y t v v' z (atLaunch_abs hc hf j u)
        _ (mul_nonneg hL dist_nonneg) (fun d => ha.change j P _ hq v hv v' hv' d z) i
  · intro j P v hv
    let W := validInputs γ H₀ hw M B R c b σ j P
    refine rate_integral_continuous (F := fun q : StepInput c b σ =>
        fun z => (G j P q.1.1 q.2 q.1.2 v z).rate)
      (s := W) (N := N) (B := D*L) ?_ (fun q hq => hb j P q hq v hv) ?_ ?_
    · intro q _ i
      exact actual_rate_meas hr hc hφ hw.1 hB j P q.1.1 q.2 q.1.2 v hv i
    · exact fun q _ _ hz => off_cellUnion hN f j P q.1.1 q.2 q.1.2 v hz
    · exact ha.at_space hN j P v hv

end Glass.LeafTable
