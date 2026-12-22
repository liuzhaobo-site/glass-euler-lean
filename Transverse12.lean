import Paper.Defs.Euler
import Paper.Sections.Speed

/-!
§4.1, inequality (4.5). A portion is followed throughout its life,
extending its position by constants before birth and after death.
The two families of portions can have different index sets.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical NNReal Topology
namespace Glass.New12

variable {Γ X : ℝ → ℝ} {κ h s t x : ℝ}

/-- The derivative condition is on Γ ∘ X, to include a stationary front
held at a corner of Γ. The common speed ceiling 2 covers artificial waves. -/
structure Transverse (Γ X : ℝ → ℝ) (κ : ℝ) : Prop where
  speed : LipschitzOnWith 2 X (Icc 0 8)
  lip : ∃ L : ℝ≥0, LipschitzOnWith L (Γ ∘ X) (Icc 0 8)
  slope : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 8),
    ∃ v, HasDerivAt (Γ ∘ X) v t ∧ κ ≤ 1 - v

theorem transverse_chain {L : ℝ≥0} (hg : LipschitzWith L Γ)
    (hv : LipschitzOnWith 2 X (Icc 0 8))
    (h : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 8),
      ∃ v w, HasDerivAt X v t ∧ HasDerivAt Γ w (X t) ∧ κ ≤ 1 - w*v) :
    Transverse Γ X κ := by
  refine ⟨hv,⟨_,hg.comp_lipschitzOnWith hv⟩,?_⟩
  filter_upwards [h] with t ht
  obtain ⟨v,w,hv',hw,hk⟩ := ht
  exact ⟨_,hw.comp t hv',hk⟩

theorem Transverse.secant (h : Transverse Γ X κ) (hs : s ∈ Icc (0:ℝ) 8)
    (ht : t ∈ Icc (0:ℝ) 8) (hst : s ≤ t) :
    κ * (t-s) ≤ (t-Γ (X t)) - (s-Γ (X s)) := by
  obtain ⟨L,hl⟩ := h.lip
  refine secant_of_ae_speed LipschitzWith.id.lipschitzOnWith hl ?_ s hs t ht hst
  filter_upwards [h.slope] with x hx
  obtain ⟨v,hv,hk⟩ := hx
  exact ⟨1,v,hasDerivAt_id x,hv,hk⟩

/-- Diameter in time, also for a tube meeting a birth or the final time. -/
theorem Transverse.duration (e : Transverse Γ X κ) (hk : 0 < κ)
    (hs : s ∈ Icc (0:ℝ) 8) (ht : t ∈ Icc (0:ℝ) 8)
    (h₁ : |s - Γ (X s)| ≤ h) (h₂ : |t - Γ (X t)| ≤ h) :
    |t-s| ≤ 2*h/κ := by
  rw [le_div_iff₀' hk]
  rcases le_total s t with hst|hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    linarith only [e.secant hs ht hst,(abs_le.mp h₁).1,(abs_le.mp h₂).2]
  · rw [abs_of_nonpos (sub_nonpos.mpr hts)]
    linarith only [e.secant ht hs hts,(abs_le.mp h₁).2,(abs_le.mp h₂).1]

theorem Transverse.once (e : Transverse Γ X κ) (hk : 0 < κ) :
    {s ∈ Icc (0:ℝ) 8 | s = Γ (X s)}.Subsingleton := by
  intro s hs t ht
  have h := e.duration (h := 0) hk hs.1 ht.1
    (by rw [sub_eq_zero.mpr hs.2,abs_zero]) (by rw [sub_eq_zero.mpr ht.2,abs_zero])
  rw [mul_zero,zero_div] at h
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h)).symm

/-- A single interval of length 4h/κ covers the entire swept portion,
even when X changes speed many times. -/
theorem Transverse.sweep (e : Transverse Γ X κ) (hk : 0 < κ) :
    ∃ a : ℝ, ∀ s ∈ Icc (0:ℝ) 8, |s-Γ (X s)| ≤ h → X s ∈ Icc a (a+4*h/κ) := by
  let A := {x : ℝ | ∃ s ∈ Icc (0:ℝ) 8, |s-Γ (X s)| ≤ h ∧ X s = x}
  have d : ∀ u ∈ A, ∀ v ∈ A, u ≤ v + 4*h/κ := by
    rintro _ ⟨s,hs,h₁,rfl⟩ _ ⟨t,ht,h₂,rfl⟩
    have hd := e.speed.dist_le_mul _ hs _ ht
    rw [Real.dist_eq,Real.dist_eq] at hd
    norm_num at hd
    have he := hd.trans (mul_le_mul_of_nonneg_left (e.duration hk ht hs h₂ h₁)
      (by norm_num : (0:ℝ) ≤ 2))
    rw [← mul_div_assoc] at he
    linarith only [(abs_le.mp he).2,show 2*(2*h)/κ = 4*h/κ by ring]
  refine ⟨sSup A - 4*h/κ,fun s hs h₁ => ?_⟩
  have hm : X s ∈ A := ⟨s,hs,h₁,rfl⟩
  have hu : X s + 4*h/κ ∈ upperBounds A := fun u h => d u h _ hm
  rw [sub_add_cancel]
  exact ⟨sub_le_iff_le_add.mpr (csSup_le ⟨_,hm⟩ hu),le_csSup ⟨_,hu⟩ hm⟩

variable {ι : Type*} [Fintype ι] {L : ℝ} {U V : Path}

/-- At a fixed vertical line, each jump is charged to the portions
intersected. A portion is counted at most once in this majorant.
This is a local front decomposition, not an integrated trace estimate. -/
structure FrontCover (ι : Type*) [Fintype ι] (L κ : ℝ) (Γ : ℝ → ℝ) (U : Path) where
  X : ι → ℝ → ℝ
  m : ι → ℝ
  nonneg : ∀ i, 0 ≤ m i
  motion : ∀ i, Transverse Γ (X i) κ
  jumps : ∀ᵐ x ∂dx L, ∀ t ∈ Ioo (0:ℝ) 8,
    ‖U (Γ x) x - U t x‖ ≤
      ∑ i, if ∃ s ∈ uIcc t (Γ x), X i s = x then m i else 0


/-- Uniform in the time offset, with no measurability assumption on
the set of all crossing times of a particular portion. -/
theorem FrontCover.envelope (P : FrontCover ι L κ Γ U) (hk : 0 < κ) (hh : 0 < h)
    (hg : ∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8) :
    ∃ A : ℝ → ℝ, Integrable A (dx L) ∧
      (∫ x, A x ∂dx L) ≤ 4*h/κ * ∑ i, P.m i ∧
      ∀ᵐ x ∂dx L, ∀ t ∈ Ioo (0:ℝ) 8, |t-Γ x| ≤ h →
        ‖U (Γ x) x - U t x‖ ≤ A x := by
  choose a ha using fun i => (P.motion i).sweep (h := h) hk
  let I := fun i => Icc (a i) (a i + 4*h/κ)
  let R := fun i => (I i).indicator (fun _ => P.m i)
  have hR (i) (_ : i ∈ Finset.univ) : Integrable (R i) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have hi := integrable_finsetSum Finset.univ hR
  have hp (i : ι) (x : ℝ) : 0 ≤ R i x :=
    indicator_nonneg (fun _ _ => P.nonneg i) x
  refine ⟨fun x => ∑ i, R i x,hi.integrableOn,?_,?_⟩
  · refine (setIntegral_le_integral hi (ae_of_all _ fun x =>
      Finset.sum_nonneg fun i _ => hp i x)).trans ?_
    rw [integral_finsetSum _ hR,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    unfold R I
    rw [integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (le_add_of_nonneg_right (by positivity)),smul_eq_mul,
      add_sub_cancel_left]
  · unfold dx
    filter_upwards [P.jumps,ae_restrict_mem measurableSet_Ioo] with x hx hmem
    intro t ht hdist
    refine (hx t ht).trans (Finset.sum_le_sum fun i _ => ?_)
    split
    · next hhit =>
        obtain ⟨s,hs,heq⟩ := hhit
        have hh₁ : s ∈ Icc (0:ℝ) 8 :=
          uIcc_subset_Icc (Ioo_subset_Icc_self ht) (hg x hmem) hs
        have hh₂ : |s - Γ (P.X i s)| ≤ h := by
          rw [heq,← Real.dist_eq]
          rw [← Real.dist_eq] at hdist
          exact (Real.dist_right_le_of_mem_uIcc hs).trans hdist
        have hm : x ∈ I i := heq ▸ ha i s hh₁ hh₂
        exact (indicator_of_mem hm (fun _ => P.m i)).symm.le
    · exact hp i x

/-- Choose the averaging side separately at each x. This works even for
traces touching the top or bottom of the time strip. -/
private theorem average {d e g : ℝ} {f : ℝ → ℝ}
    (hh : 0 < h) (hh' : h ≤ 4) (hg : g ∈ Icc 0 8)
    (hi : Integrable f (dx 8)) (hf : ∀ t, 0 ≤ f t)
    (hd : ∀ t ∈ Ioo (0:ℝ) 8, |t-g| ≤ h → d ≤ e + f t) :
    d ≤ e + h⁻¹ * ∫ t, f t ∂dx 8 := by
  let a := if g ≤ 4 then g else g-h
  have ha : 0 ≤ a ∧ a+h ≤ 8 ∧ a ≤ g ∧ g ≤ a+h := by
    unfold a
    split <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith [hg.1,hg.2]
  have hsub : Ioo a (a+h) ⊆ Ioo (0:ℝ) 8 := Ioo_subset_Ioo ha.1 ha.2.1
  have hc : IntegrableOn (fun _ : ℝ => d-e) (Ioo a (a+h)) := integrableOn_const (by simp)
  have hi' : IntegrableOn f (Ioo (0:ℝ) 8) := hi
  have hcmp : (∫ _ in Ioo a (a+h), d-e) ≤ ∫ t in Ioo (0:ℝ) 8, f t := by
    refine (setIntegral_mono_on hc (hi'.mono_set hsub) measurableSet_Ioo ?_).trans
      (setIntegral_mono_set hi' (ae_of_all _ hf) hsub.eventuallySubset)
    intro t ht
    have hnear : |t-g| ≤ h := by
      rw [abs_le]
      constructor <;> linarith [ha.2.2.1,ha.2.2.2,ht.1,ht.2]
    linarith only [hd t (hsub ht) hnear]
  rw [setIntegral_const,Real.volume_real_Ioo_of_le (le_add_of_nonneg_right hh.le),
    add_sub_cancel_left,smul_eq_mul] at hcmp
  rw [add_comm,← sub_le_iff_le_add,inv_mul_eq_div,le_div_iff₀' hh]
  exact hcmp



def graphTrace (Γ : ℝ → ℝ) (U : Path) : Profile := fun x => U (Γ x) x

variable {ν : Type*} [Fintype ν]

/-- (4.5), with time first in the double integral and the two mass
budgets visible. The graph trace is evaluated on specified representatives. -/
theorem transverse_estimate (P : FrontCover ι L κ Γ U) (Q : FrontCover ν L κ Γ V)
    (hk : 0 < κ) (hh : 0 < h) (hh' : h ≤ 4)
    (hg : ∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8)
    (hu : Integrable (graphTrace Γ U) (dx L)) (hv : Integrable (graphTrace Γ V) (dx L))
    (hi : IntegrableOn (fun z : ℝ × ℝ => ‖U z.1 z.2 - V z.1 z.2‖) (strip L 8)) :
    l1 L (graphTrace Γ U) (graphTrace Γ V) ≤
      4*h/κ * ((∑ i, P.m i) + ∑ i, Q.m i) +
      h⁻¹ * ∫ t in Ioo (0:ℝ) 8, l1 L (U t) (V t) := by
  obtain ⟨A,hA,hA',hU⟩ := P.envelope hk hh hg
  obtain ⟨B,hB,hB',hV⟩ := Q.envelope hk hh hg
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx 8) := by unfold dx; infer_instance
  let F := fun z : ℝ × ℝ => ‖U z.1 z.2 - V z.1 z.2‖
  have hF : Integrable F ((dx 8).prod (dx L)) := by
    rw [dx,dx,Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hi
  have hs : (∫ x, ∫ t, F (t,x) ∂dx 8 ∂dx L) =
      ∫ t in Ioo (0:ℝ) 8, l1 L (U t) (V t) := by
    rw [← integral_prod_symm F hF,integral_prod F hF]
    rfl
  have hi' := hF.integral_prod_right.const_mul h⁻¹
  refine (integral_mono_ae (hu.sub hv).norm ((hA.add hB).add hi') ?_).trans ?_
  · filter_upwards [hU,hV,hF.prod_left_ae,
      show ∀ᵐ x ∂dx L, x ∈ Ioo 0 L from ae_restrict_mem measurableSet_Ioo] with x h₁ h₂ h₃ hx
    refine average hh hh' (hg x hx) h₃ (fun _ => norm_nonneg _) ?_
    intro t ht hd
    have h₄ := h₁ t ht hd
    have h₅ := h₂ t ht hd
    have h₆ := norm_sub_le_norm_sub_add_norm_sub (U (Γ x) x) (U t x) (V (Γ x) x)
    have h₇ := norm_sub_le_norm_sub_add_norm_sub (U t x) (V t x) (V (Γ x) x)
    rw [norm_sub_rev (V (Γ x) x)] at h₅
    change ‖U (Γ x) x - V (Γ x) x‖ ≤ A x + B x + ‖U t x - V t x‖
    linarith only [h₄,h₅,h₆,h₇]
  · rw [integral_add' (hA.add hB) hi',integral_add' hA hB,integral_const_mul,hs,mul_add]
    exact add_le_add (add_le_add hA' hB') le_rfl

/-- The form with a common initial budget in the manuscript. -/
theorem transverse_budget {C V₀ : ℝ} (P : FrontCover ι L κ Γ U) (Q : FrontCover ν L κ Γ V)
    (hk : 0 < κ) (hh : 0 < h) (hh' : h ≤ 4)
    (hg : ∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8)
    (hu : Integrable (graphTrace Γ U) (dx L)) (hv : Integrable (graphTrace Γ V) (dx L))
    (hi : IntegrableOn (fun z : ℝ × ℝ => ‖U z.1 z.2 - V z.1 z.2‖) (strip L 8))
    (hP : ∑ i, P.m i ≤ C*V₀) (hQ : ∑ i, Q.m i ≤ C*V₀) :
    l1 L (graphTrace Γ U) (graphTrace Γ V) ≤
      8*C*V₀*h/κ + h⁻¹ * ∫ t in Ioo (0:ℝ) 8, l1 L (U t) (V t) := by
  refine (transverse_estimate P Q hk hh hh' hg hu hv hi).trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (add_le_add hP hQ)
    (by positivity : 0 ≤ 4*h/κ)).trans_eq (by ring)



/-- The two sequences can have unrelated numbers of tracked portions.
No identification of a trace with an arbitrary spacetime representative
is needed. The limit is independent of the approximation sequence. -/
theorem transverse_stability {α β : ℕ → Type*} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
    {U V : ℕ → Path} {C V₀ : ℝ}
    (P : ∀ n, FrontCover (α n) L κ Γ (U n)) (Q : ∀ n, FrontCover (β n) L κ Γ (V n))
    (hk : 0 < κ) (hc : 0 ≤ C) (hv₀ : 0 ≤ V₀)
    (hg : ∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8)
    (hu : ∀ n, Integrable (graphTrace Γ (U n)) (dx L))
    (hv : ∀ n, Integrable (graphTrace Γ (V n)) (dx L))
    (hi : ∀ n, IntegrableOn (fun z : ℝ × ℝ => ‖U n z.1 z.2 - V n z.1 z.2‖) (strip L 8))
    (hP : ∀ n, ∑ i, (P n).m i ≤ C*V₀) (hQ : ∀ n, ∑ i, (Q n).m i ≤ C*V₀)
    (he : Tendsto (fun n => ∫ t in Ioo (0:ℝ) 8, l1 L (U n t) (V n t)) atTop (𝓝 0)) :
    Tendsto (fun n => l1 L (graphTrace Γ (U n)) (graphTrace Γ (V n))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D := 8*C*V₀/κ
  have hd : 0 ≤ D := by unfold D; positivity
  let r := min 4 (ε/2/(D+1))
  have hr : 0 < r := by unfold r; positivity
  have hr' : 8*C*V₀*r/κ ≤ ε/2 := by
    rw [show 8*C*V₀*r/κ = D*r by unfold D; ring]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le).trans
      ((le_div_iff₀' (by positivity : 0 < D+1)).mp (min_le_right _ _))
  have hlim := he.const_mul r⁻¹
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hnn : 0 ≤ l1 L (graphTrace Γ (U n)) (graphTrace Γ (V n)) :=
    integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnn]
  exact (transverse_budget (P n) (Q n) hk hr (min_le_left _ _) hg (hu n) (hv n)
    (hi n) (hP n) (hQ n)).trans_lt ((add_lt_add_of_le_of_lt hr' hn).trans_eq (add_halves ε))

end Glass.New12
#print axioms Glass.New12.Transverse.once
#print axioms Glass.New12.transverse_estimate
#print axioms Glass.New12.transverse_budget
#print axioms Glass.New12.transverse_stability


