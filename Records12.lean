import Deposit12
import MeanFive12
import Trains12

/-! §5 (5.10). From physical passages and local absorption to the
entropy records used by the fixed grid. The same subsequence suffices
for both endpoint traces. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Glass.TrainMesh12.Passage
open New12 Initial12 Evolution12 Interaction12 Walk12 Walk12.Chain
open scoped Classical

variable {γ δ ε C L V η r c b B R : ℝ} {K : Set Point} {n m k z : ℕ}
  {d : TrainData n c b} {U W : Path} {M : ℝ → ℝ}
  (a : Passage d K γ δ ε C L V η r m U M)

def otherScale (L B C : ℝ) := 5*L+3*B+2+coeff C B
def recordScale (γ L B C R : ℝ) :=
  max (max (mainScale L B C) (2*R)) (16*shockCoeff γ*(otherScale L B C)^3)

theorem budget_scale (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1) (hV : V ≤ B*(c*b)) :
    0 ≤ a.otherBudget ∧ a.otherBudget ≤ otherScale L B C*√c*b ∧ mass a.a ≤ (8+B)*b := by
  have hC := a.p.coeff.le
  have hp : 0 ≤ V := (Finset.sum_nonneg fun i _ => (sizes _).1).trans a.q.early
  have hv : V ≤ B*b := hV.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hb.le hc) hB)
  have h₀ : mass a.a ≤ (8+B)*b := a.mass_le.trans (by linarith only [hv])
  have hm : mass (a.x.b 0) ≤ (8+B)*b := by
    rw [← a.p.walk.initial,a.p.stock]; exact h₀
  have ha : StartRow12.acoustic (a.x.b 0) ≤ mass (a.x.b 0) := by
    unfold StartRow12.acoustic mass
    apply Finset.sum_le_sum
    intro i _
    split
    · exact (sizes _).1
    exact le_rfl
  have ham : 0 ≤ StartRow12.acoustic (a.x.b 0) := by
    apply Finset.sum_nonneg
    intro i _
    split
    · exact le_rfl
    exact (sizes _).1
  have hs : c ≤ √c := by nlinarith [sq_sqrt (hb.trans_le hbc).le,sqrt_nonneg c]
  have he : b^2 ≤ √c*b := by rw [sq]; exact mul_le_mul_of_nonneg_right (hbc.trans hs) hb.le
  have hq : smallCost C (a.x.b 0) ≤ coeff C B*(√c*b) := by
    unfold coeff smallCost
    rw [mul_assoc,mul_assoc (8*C)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply (mul_le_mul (ha.trans hm) hm (ham.trans ha) (ham.trans (ha.trans hm))).trans
    rw [← sq,mul_pow]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  have hs' : 0 ≤ smallCost C (a.x.b 0) :=
    mul_nonneg (mul_nonneg (by positivity) ham) (ham.trans ha)
  have hd : 0 ≤ ∑ i,d.w i := Finset.sum_nonneg fun i _ => d.nonneg _
  unfold otherBudget otherScale
  refine ⟨by positivity,?_,h₀⟩
  have hv' := hV.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hb.le) hB)
  linarith only [hq,d.total,mul_le_mul_of_nonneg_left he hL,hv']

theorem finite_record (hg : 1 < γ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1) (hV : V ≤ B*(c*b))
    (hη : η ≤ 1/4) (hr : r = R*√c*b) (hm : (8+B)*b ≤ 1/2)
    (hs : otherScale L B C*√c*b ≤ 1/2) (hn : 0 < n)
    (cut : a.x.Cut k) (A : a.p.walk.Marks k) (hl : a.Local A) :
    ∃ f : ℝ → ℝ, Integrable f (dx 1) ∧
      Gain12.MainData n f γ (recordScale γ L B C R) c b d.w ∧
      (∫ y, |f y - physicalGain γ U y| ∂dx 1) ≤
        16*(1/2:ℝ)^(m+1) + 2*shockCoeff γ*η := by
  obtain ⟨z,hz⟩ := a.six
  obtain ⟨h₀,h₁,h₂⟩ := a.budget_scale hB hL hb hbc hc hV
  have ha := h₂.trans hm
  have hv := a.remainder_bound hg hη cut hz (h₁.trans hs)
  have hv' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  refine ⟨a.gain k z,a.gain_integrable hg hη cut hz (h₁.trans hs),?_,?_⟩
  · refine a.main_data A hB hL hb hbc hc hV hη cut hn hl hr
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) hv' EventuallyEq.rfl ?_
    have hγ := shockCoeff_pos hg
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
    rw [ENNReal.toReal_ofReal (by positivity)] at ht
    have hcp := (hb.trans_le hbc).le
    have hh : (√c)^3 ≤ c := by
      rw [pow_succ,sq_sqrt hcp]
      exact mul_le_of_le_one_right hcp (Real.sqrt_le_one.mpr hc)
    have hq : 0 ≤ otherScale L B C := by unfold otherScale coeff; have := a.p.coeff; positivity
    calc
      _ ≤ 16*shockCoeff γ*(otherScale L B C*√c*b)^3 := ht.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 3) (by positivity))
      _ = 16*shockCoeff γ*(otherScale L B C)^3*(√c)^3*b^3 := by ring
      _ ≤ recordScale γ L B C R*c*b^3 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_right _ _) hh (by positivity)
            ((by positivity : 0 ≤ 16*shockCoeff γ*(otherScale L B C)^3).trans
              (le_max_right _ _))) (by positivity)
  refine (a.gain_error hg hη cut hz ha).2.trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (by linarith only [ha])) (by norm_num)

def entropyShift (γ : ℝ) (f : Profile) (x : ℝ) := entropy γ (f (x+3))

theorem shifted_entropy {S : Set State} {A : ℝ≥0}
    (hS : IsCompact S) (ha : LipschitzOnWith A (entropy γ) S)
    {f g : Profile} (hf : Integrable f (dx 6)) (hg : Integrable g (dx 6))
    (hf' : ∀ᵐ x ∂dx 6, f x ∈ S) (hg' : ∀ᵐ x ∂dx 6, g x ∈ S) :
    Integrable (entropyShift γ f) (dx 1) ∧ Integrable (entropyShift γ g) (dx 1) ∧
    (∫ y, |entropyShift γ f y - entropyShift γ g y| ∂dx 1) ≤ A*l1 6 f g := by
  have : IsFiniteMeasure (dx 6) := by unfold dx; infer_instance
  obtain ⟨H,hH⟩ := hS.exists_bound_of_continuousOn ha.continuousOn
  have hi (u : Profile) (h : Integrable u (dx 6)) (hu : ∀ᵐ x ∂dx 6, u x ∈ S) :
      Integrable (fun x => entropy γ (u x)) (dx 6) :=
    (integrable_const H).mono'
      ((entropy_measurable γ).comp_aemeasurable h.aemeasurable).aestronglyMeasurable
      (hu.mono fun _ hx => hH _ hx)
  have hs : Ioo ((0:ℝ)+3) (1+3) ⊆ Ioo 0 6 := Ioo_subset_Ioo (by norm_num) (by norm_num)
  have hu (u : ℝ → ℝ) (hu : Integrable u (dx 6)) : Integrable (fun x => u (x+3)) (dx 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    apply (IntervalIntegrable.comp_add_right_iff).mpr
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      (hu.mono_measure (Measure.restrict_mono hs le_rfl))
  have h₁ := hi f hf hf'
  have h₂ := hi g hg hg'
  refine ⟨hu _ h₁,hu _ h₂,?_⟩
  let p (x : ℝ) := |entropy γ (f x)-entropy γ (g x)|
  have hp : Integrable p (dx 6) := (h₁.sub h₂).abs
  change (∫ y in Ioo (0:ℝ) 1, p (y+3)) ≤ _
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right p,intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_mono_set hp (ae_of_all _ fun _ => abs_nonneg _)
    (Eventually.of_forall hs)).trans ?_
  rw [l1,← integral_const_mul]
  apply integral_mono_ae hp ((hf.sub hg).norm.const_mul _)
  filter_upwards [hf',hg'] with x hx hy
  exact ha.norm_sub_le hx hy

theorem endpoint_control (hg : 1 < γ) (hk : IsCompact K)
    (hw : Admissible γ 6 8 W) (hi : ∀ t ∈ Icc (0:ℝ) 8, Integrable (W t) (dx 6)) :
    ∃ A : ℝ≥0, ∀ {δ η : ℝ} {m : ℕ} {F : Path} {M : ℝ → ℝ}
      (_ : Passage d K γ δ ε C L V η r m F M)
      {t : ℝ} (_ : t ∈ Icc (0:ℝ) 8),
      Integrable (entropyShift γ (F t)) (dx 1) ∧
      Integrable (entropyShift γ (W t)) (dx 1) ∧
      (∫ y, |entropyShift γ (F t) y - entropyShift γ (W t) y| ∂dx 1) ≤ A*l1 6 (F t) (W t) := by
  obtain ⟨R,hR,hr,hw'⟩ := hw.2.1
  let S := insert (reference γ) (rowGas γ '' K) ∪ R
  have hs : IsCompact S := ((hk.image (rowGas_smooth γ).continuous).insert _).union hR
  have hp : S ⊆ {u | Physical γ u} := by
    rintro u ((rfl|⟨p,_,rfl⟩)|h)
    · exact physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
    · exact gasState_physical hg _ _ _
    exact hr h
  have hd : ContDiffOn ℝ 1 (entropy γ) {u | Physical γ u} := (entropy_smooth hg).of_le (by decide)
  obtain ⟨A,ha⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
    hp).exists_lipschitzOnWith_of_compact hs
  refine ⟨A,?_⟩
  intro δ η m F M a t ht
  obtain ⟨D,B,hE⟩ := a.evolves
  obtain ⟨j,hj,hjt⟩ := hE.cover t ht
  obtain ⟨_,_,est⟩ := anchored_estimates hg hk
  have hf := ((est (by norm_num) (by norm_num) le_rfl (hE.trial 6)).1.2 t ht).1
  exact shifted_entropy hs ha hf (hi t ht)
    (ae_of_all _ fun z => Or.inl ((a.range hj hjt).2 z))
    ((hw' t ht).mono fun _ h => Or.inr h)

theorem gain_trace {f : Profile}
    (he : ∀ t ∈ Icc (0:ℝ) 8, SliceEq 4 (U t) (W t))
    (hi : SliceEq 4 (U 0) (fun x => New12.train γ b d.w d.z f (x-3))) :
    physicalGain γ W =ᵐ[dx 1] Trains.sal γ (fun x => U 6 (x+3)) - Trains.sal γ f := by
  have shift (p q : Profile) (h : SliceEq 4 p q) :
      ∀ᵐ x ∂dx 1, p (x+3) = q (x+3) := by
    have he := (measurePreserving_add_right volume (3:ℝ)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioo).mp h)
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae he] with x hx he'
    apply he'
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  filter_upwards [shift _ _ (he 6 (by norm_num)),shift _ _ (he 0 (by norm_num)),
    shift _ _ hi,ae_restrict_mem measurableSet_Ioo] with x h₁ h₂ h₃ hx
  simp only [physicalGain,Trains.sal,Pi.sub_apply,← h₁,← h₂,h₃,add_sub_cancel_right,New12.train,
    ite_eq_left hx]

theorem to_records {g : ℝ → ℝ} {J : ℝ} {w : Fin n → ℝ}
    (aux : ∀ ζ : ℝ, 0 < ζ → Integrable g (dx 1) ∧
      ∃ f, Integrable f (dx 1) ∧ Gain12.MainData n f γ J c b w ∧
      (∫ y, |f y-g y| ∂dx 1) ≤ ζ) :
    Trains.Records γ J c b w g := by
  choose F h using fun i => (aux (mesh i) (Initial12.Row.portion i).1).2
  refine ⟨(aux 1 one_pos).1,F,fun i => (h i).1,?_,fun i => (h i).2.1⟩
  refine squeeze_zero (fun i => integral_nonneg fun _ => norm_nonneg _)
    (fun i => ?_) (show Tendsto mesh atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
  simpa only [Real.norm_eq_abs,dx] using (h i).2.2

private theorem crossing_bound {p g u v a e : ℝ → ℝ}
    (hp : Integrable p (dx 1)) (hu : Integrable u (dx 1))
    (hv : Integrable v (dx 1)) (ha : Integrable a (dx 1)) (he : Integrable e (dx 1))
    (h : a-e =ᵐ[dx 1] g) :
    Integrable g (dx 1) ∧
      (∫ y, |p y-g y| ∂dx 1) ≤ (∫ y, |p y-(u y-v y)| ∂dx 1) +
        (∫ y, |u y-a y| ∂dx 1) + (∫ y, |v y-e y| ∂dx 1) := by
  have hg := (ha.sub he).congr h
  refine ⟨hg,?_⟩
  have h₁ := (hp.sub (hu.sub hv)).abs
  have h₂ := (hu.sub ha).abs
  have h₃ := (hv.sub he).abs
  refine (integral_mono_ae (hp.sub hg).abs ((h₁.add h₂).add h₃) ?_).trans ?_
  · filter_upwards [h] with y hy
    simp only [Pi.sub_apply] at hy
    simp only [Pi.add_apply,Pi.sub_apply,← hy]
    rw [show p y-(a y-e y) = p y-(u y-v y)+(u y-a y)-(v y-e y) by ring]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  rw [integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂]
  exact le_rfl

/-- Records for the actual terminal entropy minus the prescribed initial
entropy, measured in the launch coordinates. Locality is only required
eventually, on the same subsequence that converges on the wide interval. -/
theorem records {F : ℕ → Path} {X : ℕ → ℝ → ℝ} {σ : ℕ → ℕ} {f : Profile}
    (hg : 1 < γ) (hk : IsCompact K) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1) (hV : V ≤ B*(c*b))
    (hr : r = R*√c*b) (hm : (8+B)*b ≤ 1/2)
    (hs : otherScale L B C*√c*b ≤ 1/2) (hn : 0 < n)
    (hw : Admissible γ 6 8 W) (hi : ∀ t ∈ Icc (0:ℝ) 8, Integrable (W t) (dx 6))
    (he : ∀ t ∈ Icc (0:ℝ) 8, SliceEq 4 (U t) (W t))
    (h₀ : SliceEq 4 (U 0) (fun x => New12.train γ b d.w d.z f (x-3)))
    (hσ : StrictMono σ)
    (lim : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 8, l1 6 (F (σ j) t) (W t) < ζ)
    (hloc : ∀ᶠ j in atTop, ∃ a : Passage d K γ (r*mesh (σ j)) ε C L V (mesh (σ j)/2) r
      (σ j) (F (σ j)) (X (σ j)), ∃ l, a.x.Cut l ∧ ∃ A : a.p.walk.Marks l, a.Local A) :
    Trains.Records γ (recordScale γ L B C R) c b d.w
      (Trains.sal γ (fun x => U 6 (x+3)) - Trains.sal γ f) := by
  obtain ⟨A,hA⟩ := endpoint_control (d := d) (ε := ε) (C := C) (L := L) (V := V)
    (r := r) hg hk hw hi
  have h₆ : (6:ℝ) ∈ Icc 0 8 := by norm_num
  have hz : (0:ℝ) ∈ Icc 0 8 := by norm_num
  have hd : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hη : Tendsto (fun j => mesh (σ j)/2) atTop (𝓝 0) := by
    simpa using (hd.comp hσ.tendsto_atTop).div_const 2
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have hp : Tendsto (fun j => 16*(1/2:ℝ)^(σ j+1)+2*shockCoeff γ*(mesh (σ j)/2))
      atTop (𝓝 0) := by
    simpa [pow_succ] using (((hpow.comp hσ.tendsto_atTop).mul_const (1/2:ℝ)).const_mul 16).add
      (hη.const_mul (2*shockCoeff γ))
  have ht (t : ℝ) (h : t ∈ Icc (0:ℝ) 8) :
      Tendsto (fun j => (A:ℝ)*l1 6 (F (σ j) t) (W t)) atTop (𝓝 0) := by
    have h' : Tendsto (fun j => l1 6 (F (σ j) t) (W t)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro e he
      filter_upwards [lim e he] with j hj
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
      exact hj t h
    simpa using h'.const_mul (A:ℝ)
  apply to_records
  intro ζ hζ
  have hend := ((hp.add (ht 6 h₆)).add (ht 0 hz)).eventually
    (gt_mem_nhds (by simpa using hζ : (0:ℝ)+0+0 < ζ))
  obtain ⟨j,⟨a,l,hcut,mark,hl⟩,hη',hj⟩ := (hloc.and
    ((hη.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))).and hend)).exists
  obtain ⟨p,hp,hdata,herr⟩ := a.finite_record hg hB hL hb hbc hc hV hη' hr hm hs hn hcut mark hl
  obtain ⟨hu,ha,hu'⟩ := hA a h₆
  obtain ⟨hv,he',hv'⟩ := hA a hz
  have hbnd := crossing_bound hp hu hv ha he' (gain_trace (d := d) he h₀)
  exact ⟨hbnd.1,p,hp,hdata,hbnd.2.trans
    ((add_le_add (add_le_add herr hu') hv').trans hj.le)⟩

end Glass.TrainMesh12.Passage

