import Paper.Sections.TransportEstimate
import Next.ForwardExtract

/-!
12-page manuscript, §9.2. The compatibility error, the signed transport
pairings and an optional ordinary-wave remainder have different origins.
Neither a limit path nor an entropy condition for all convex pairs is assumed.
-/
noncomputable section
open Set MeasureTheory Filter Metric Real
open scoped Matrix.Norms.Operator Topology
namespace Glass.New12
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V J B w e : ℝ} {p : State} {U : Path} {N : ℕ}

/-- w is the actual mesh width. N is the number of principal waves.
e allows an additional nonquantitative vanishing transport error. -/
def reverseError (w : ℝ) (N : ℕ) (e : ℝ) : ℝ :=
  √w + ((N:ℝ)⁻¹)^16 + w^2 + e

theorem reverseError_zero {w e : ℕ → ℝ} {N : ℕ → ℕ}
    (hw : Tendsto w atTop (𝓝 0)) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => reverseError (w n) (N n) (e n)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  simpa [reverseError] using
    ((hw.sqrt.add (hnat.inv_tendsto_atTop.pow 16)).add (hw.pow 2)).add he

/-- Split input before the weak residual is formed. In the last estimate
the signed integral is taken before absolute values, as required by (9.10). -/
theorem transport_of_split {ι : Type} [Fintype ι] {A : ℝ → GasMatrix}
    {q : ℝ → ι → ℝ → ℝ} {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}
    (hb : 0 ≤ B) (hv : 0 ≤ V) (he : 0 ≤ e)
    (hm : StripMeasurable 1 H U) (sys : TrialSystem γ H V J p U A q c R)
    (hs : TrialSigns γ c R H)
    (ha : ∀ᵐ x ∂dx 1, AbsolutelyContinuousOnInterval (fun t => trialZ γ U t x) 0 H)
    (hi : IntegrableOn (fun z => ‖trialPhi q c R z.1 z.2‖) (strip 1 H))
    (herr : IntegrableOn (fun z =>
      ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) (strip 1 H))
    (hp : TrialPairings γ H U q c R)
    (h98 : (∫ z in strip 1 H, ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖)
      ≤ B*V*(√w + ((N:ℝ)⁻¹)^16))
    (h910 : ∀ i : Fin 3, ∀ φ : Test, UnitTest 1 H φ →
      |∫ z in strip 1 H, trialTransport γ U q c R z i * φ z| ≤ B*V*(√w + w^2 + e)) :
    TransportTrial γ H V J (B*V) (reverseError w N e) p U := by
  refine ⟨hm,ι,inferInstance,A,q,c,R,sys,hs,ha,hi,herr,hp,?_,?_⟩
  · refine h98.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hb hv))
    unfold reverseError
    linarith only [sq_nonneg w,he]
  · intro i φ hφ
    refine (h910 i φ hφ).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hb hv))
    unfold reverseError
    linarith only [show 0 ≤ ((N:ℝ)⁻¹)^16 by positivity]

/-- Derive the time modulus, weak equation and one-sided entropy error
without assuming any BV or time-continuity budget for the approximants.
All constants are independent of the label set and the mesh. -/
theorem reverse_finite (hg : 1 < γ) (hp : Physical γ p) (hH : 0 < H)
    (J : ℝ) (hB : 0 ≤ B) :
    ∃ δ C K : ℝ, 0 < δ ∧ 0 < C ∧ 0 < K ∧
    ∀ V ∈ Ioc (0:ℝ) δ, closedBall p (C*V) ⊆ {u | Physical γ u} ∧
      ∃ D : Test → ℝ, ∀ {η : ℝ} {U : Path}, 0 ≤ η →
        TransportTrial γ H V J (B*V) η p U →
        (∀ t ∈ Icc 0 H, Near 1 p (C*V) (U t)) ∧
        EntropyBudget γ 1 H p (C*V^3) U ∧ TrialEstimate γ H (K*V) η D U := by
  obtain ⟨d,C,hd,hC,hsize⟩ := trialBound (J := J) hg hp hH.le
  obtain ⟨r,hr,hphys⟩ := nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show p ∈ {u | Physical γ u} from hp))
  obtain ⟨a,K,ha,hK,hmod⟩ := conserved_trial_drift (J := J) hg hp hH.le
  obtain ⟨s,F,hs,hF,hweak⟩ := trial_weak_bound hg hH.le p
  obtain ⟨b,hb,hsmall⟩ := trial_matrix_small hg hH.le p hs
  obtain ⟨g,hg',htest⟩ := test_from_unit 1 H
  refine ⟨min (min d (r/C)) (min a b), C, K*(1+B), by positivity,hC,by positivity,?_⟩
  intro V hV
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hV.2
  obtain ⟨hd',hr'⟩ := le_min_iff.mp h₁
  obtain ⟨ha',hb'⟩ := le_min_iff.mp h₂
  have hv := hV.1
  have hk := (closedBall_subset_closedBall (x := p) ((le_div_iff₀' hC).mp hr')).trans hphys
  refine ⟨hk,fun φ => (g φ*F + g φ)*(B*V),?_⟩
  rintro η U hη ⟨hm,ι,inst,A,q,c,R,sys,ht,hac,hi,he,hpair,herr,htr⟩
  have hnear := hsize V ⟨hv.le,hd'⟩ sys
  have hn (t) (h : t ∈ Icc 0 H) := (hnear t h).2.2 1
  have hu := strip_ball (mul_pos hC hv) hm hn
  have hz : ∀ᵐ z ∂volume.restrict (strip 1 H),
      ‖trialZ γ U z.1 z.2 - stateMatrix γ p‖ ≤ s :=
    ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      (fun z h => hsmall V ⟨hv.le,hb'⟩ sys z.1 (Ioo_subset_Icc_self h.1) z.2)
  refine ⟨hn,fun t h => Eventually.of_forall (hnear t h).1,hm,?_,?_,?_⟩
  · intro u h₀ t h₁
    refine (hmod V ⟨hv.le,ha'⟩ sys hac hi he u h₀ t h₁).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hK.le (le_add_of_nonneg_right hB)) hv.le) (abs_nonneg _)
    · refine (mul_le_mul_of_nonneg_left herr hK.le).trans ?_
      linarith only [show 0 ≤ K*V*η by positivity]
  · intro i φ hφ
    let l : State →L[ℝ] ℝ := EuclideanSpace.proj i
    have hf := bounded_state_integral hm hu l.continuous.measurable l.continuous.continuousOn
    have hflux := bounded_state_integral hm hu (l.continuous.measurable.comp (flux_measurable γ))
      (l.continuous.comp_continuousOn ((flux_smooth γ).continuousOn.mono hk))
    obtain ⟨hm',ht'⟩ := htest (fun z => trialTransport γ U q c R z i) _ (htr i) φ hφ.toC1
    obtain ⟨h₁,h₂,h₃⟩ := hpair i
    refine (hweak sys hac hz he i hf hflux h₁ h₂ h₃ φ (g φ) hφ.toC1 ht').trans ?_
    have hg₀ := hg' φ
    exact (add_le_add (mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ g φ*F)) hm').trans_eq
      (by ring)
  · intro φ hφ hn'
    have hs' := bounded_state_integral hm hu
      (entropy_measurable γ) ((entropy_smooth hg).continuousOn.mono hk)
    have hφ' := (htest (fun z => trialTransport γ U q c R z 0) _ (htr 0) φ hφ.toC1).2
    refine le_trans ?_ (trial_entropy_weak hg hH.le sys ht hac hs' he hφ hn'
      (fun z => (le_abs_self _).trans (hφ' z)))
    apply neg_le_neg
    refine (mul_le_mul_of_nonneg_left herr (hg' φ).le).trans ?_
    have hg₀ := hg' φ
    linarith only [show 0 ≤ g φ*F*(B*V)*η by positivity]


/-- The time-reversed path is an entropy solution for all convex entropy
pairs. Entropy order is stated at every ordered pair of times, almost
everywhere in space. The exceptional set can depend on the pair of times. -/
def ReverseConclusion (γ H ρ d K : ℝ) (p : State) (U : ℕ → Path) : Prop :=
  ∃ (W : Path) (σ : ℕ → ℕ), StrictMono σ ∧
    Budget 1 H p ρ W ∧ LipBound 1 H K W ∧ EntropyBudget γ 1 H p d W ∧
    SliceEq 1 (W 0) (const p) ∧ ReverseWeak γ 1 H W ∧
    Admissible γ 1 H (fun t => W (H-t)) ∧
    (∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s ≤ t →
      ∀ᵐ x ∂dx 1, entropy γ (W (H-s) x) ≤ entropy γ (W (H-t) x)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 H, l1 1 (U (σ j) t) (W t) < ε

/-- Compactness for the new schedule, with no assumption of continuity
of the approximants in time, no finite-mesh entropy admissibility and
no prescribed limiting subsequence. The BV bound is derived above. -/
theorem reverse_limit (hg : 1 < γ) (hp : Physical γ p) (hH : 0 < H)
    (J : ℝ) (hB : 0 ≤ B) :
    ∃ δ C K : ℝ, 0 < δ ∧ 0 < C ∧ 0 < K ∧
    ∀ V ∈ Ioc (0:ℝ) δ, ∀ {w e : ℕ → ℝ} {N : ℕ → ℕ} {U : ℕ → Path},
      Tendsto w atTop (𝓝 0) → Tendsto N atTop atTop →
      (∀ n, 0 ≤ e n) → Tendsto e atTop (𝓝 0) →
      (∀ n, SliceEq 1 (U n 0) (const p)) →
      (∀ n, TransportTrial γ H V J (B*V) (reverseError (w n) (N n) (e n)) p (U n)) →
      ReverseConclusion γ H (C*V) (C*V^3) (K*V) p U := by
  obtain ⟨δ,C,K,hδ,hC,hK,hfin⟩ := reverse_finite hg hp hH J hB
  refine ⟨δ,C,K,hδ,hC,hK,?_⟩
  intro V hV w e N U hw hN he he' hstart htr
  obtain ⟨hk,D,hD⟩ := hfin V hV
  let a := fun n => reverseError (w n) (N n) (e n)
  have ha : Tendsto a atTop (𝓝 0) := reverseError_zero hw hN he'
  have hA (t : ℝ) : Tendsto (fun n => t*a n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.const_mul t
  have ha' (n : ℕ) : 0 ≤ a n := by
    have := he n
    unfold a reverseError
    positivity
  have htrial (n) := hD (ha' n) (htr n)
  have hweak (i : Fin 3) (φ : Test) (ht : IsTest 1 H φ) :
      Tendsto (fun n => weak 1 H (U n) (fun u => u i) (fun u => -(flux γ u i)) φ)
        atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n => D φ*a n)
      (fun n => (htrial n).2.2.2.2.1 i φ ht) (hA _)
  have hent (φ : Test) (ht : IsTest 1 H φ) (hn : ∀ z, 0 ≤ φ z) :
      ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
        ∀ n, f n ≤ weak 1 H (U n) (entropy γ) (fun _ => 0) φ :=
    ⟨fun n => -(D φ * a n),by simpa using (hA (D φ)).neg,
      fun n => (htrial n).2.2.2.2.2 φ ht hn⟩
  have hr := mul_pos hC hV.1
  obtain ⟨W,σ,hσ,hb,hl,hm,hrev,hconv⟩ :=
    trial_limit hg one_pos hr hk (V := U) (fun n => (htrial n).1)
      (hA (K*V)) (fun n => (htrial n).2.2.2.1) (fun n => (htrial n).2.2.1) hweak hent
  obtain ⟨hb',_,hm'⟩ := reverse_regularity hb hl hm
  have hphys := physical_of_reverse hrev
  have had := admissible_of_physical_weak hg one_pos hH hr hk hb' hm' hphys
  have hc (t : ℝ) (ht : t ∈ Icc 0 H) :
      Tendsto (fun n => l1 1 (U (σ n) t) (W t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hconv ε hε] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
    exact hn t ht
  refine ⟨W,σ,hσ,hb,hl,?_,?_,hrev,had,?_,hconv⟩
  · intro t ht
    have hp' : ∀ᵐ x ∂dx 1, Physical γ (W t x) := by
      filter_upwards [near_ae hr.le (hb.2 t ht)] with x hx
      exact hk (mem_closedBall.mpr (by rwa [dist_eq_norm]))
    exact (slice_bounds_closed hg one_pos hr (hb.1 t ht).1 hp'
      (fun n => (htrial (σ n)).1 t ht) (fun n => (htrial (σ n)).2.1 t ht) (hc t ht)).2
  · have ht := left_mem_Icc.mpr hH.le
    exact slice_eq_closed (hb.1 0 ht).1 (fun n => ((htrial (σ n)).1 0 ht).1)
      (hc 0 ht) (fun n => hstart (σ n))
  · intro s hs t ht hst
    exact weak_order hg hH hr hk hb' hm' hphys hs ht hst


/-- The same subsequence is used for the matching, where the forward
trial is required only to satisfy the error conditions of ForwardApprox. -/
theorem match_from_reverse {T ρ d C K : ℝ} {f : Profile} {F R : ℕ → Path}
    (hg : 1 < γ) (ht : 0 < T) (hh : 0 < H) (hr : 0 < ρ)
    (hc : closedBall (reference γ) ρ ⊆ {u | Physical γ u}) (hi : Integrable f (dx 1))
    (hf : ForwardApprox γ T f F)
    (hp : ∀ n, TrialPair γ T H ρ d (reference γ) (F n) (R n))
    {δ : ℝ} (h : ReverseConclusion γ H C δ K (reference γ) R) :
    Matched γ 1 T H ρ d (reference γ) f := by
  obtain ⟨W,σ,hσ,hb,_,_,_,_,had,_,hconv⟩ := h
  exact match_trials_subseq hg ht hh hr hc hi hf hp ⟨W,σ,hσ,hb.1,had,hconv⟩

end Glass.New12
#print axioms Glass.New12.transport_of_split
#print axioms Glass.New12.reverse_finite
#print axioms Glass.New12.reverse_limit
#print axioms Glass.New12.match_from_reverse
