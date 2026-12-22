import Paper.Sections.InterpError
import Paper.Sections.Align
import Paper.Sections.Charts
import Paper.Sections.NearRep
import Paper.Sections.RelativeFlux

/-! §6.8. From matched adjacent averages to L¹ error and a pair of
exactly matched contact proxies. The input profiles need only essential BV. -/

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal
namespace Glass.New12

variable {γ ρ V : ℝ} {p : State} {n : ℕ}

def StationaryTrace (γ : ℝ) (f : Profile) : Prop :=
  ∃ P v : ℝ, ∀ᵐ x ∂dx 1, pressure γ (f x) = P ∧ f x 1 = v

theorem sampled_shift (hn : 0 < n) {star out : ℝ → ℝ}
    (hs : BoundedVariationOn star (Ioo 0 1)) (ho : BoundedVariationOn out (Ioo 0 1))
    (hv : (eVariationOn star (Ioo 0 1)).toReal + (eVariationOn out (Ioo 0 1)).toReal ≤ V)
    (he : adjacent (midSamples n star) = adjacent (midSamples n out)) :
    ∃ a : ℝ, (∀ i : Fin (n+1), midSamples n star i + a = midSamples n out i) ∧
      (∀ x ∈ Ioo (0:ℝ) 1, |star x + a - out x| ≤ V) ∧
      (∫ x in Ioo (0:ℝ) 1, |star x + a - out x|) ≤ V / (n+1:ℝ) := by
  have hN : 2 ≤ n+1 := by omega
  obtain ⟨a,ha,hv',hi⟩ := mid_entropy_shift hN hs ho he
  refine ⟨a,fun i => ?_,fun x hx => ?_,hi.trans (by gcongr)⟩
  · exact (midMean_shift hN i.isLt hs a).symm.trans (ha i i.isLt)
  · have hsa : BoundedVariationOn (fun x => star x + a) (Ioo 0 1) := by
      rw [BoundedVariationOn,hv']
      exact hs
    have hm := midCell_subset hN (Nat.succ_pos n)
    have h₁ := midMean_oscillation hN le_rfl hm hsa hx
    have h₂ := midMean_oscillation hN le_rfl hm ho hx
    rw [ha _ (Nat.succ_pos n),hv'] at h₁
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le_norm_sub_add_norm_sub (star x+a) _ (out x)).trans
      ((add_le_add h₁ ((norm_sub_rev _ _).le.trans h₂)).trans hv)

private theorem sample_congr {f g : Profile} (hn : 0 < n) (h : SliceEq 1 f g) :
    midSamples n (entropy γ ∘ f) = midSamples n (entropy γ ∘ g) := by
  funext i
  unfold midSamples midMean
  rw [integral_congr_ae (ae_mono (Measure.restrict_mono
    (midCell_subset (by omega : 2 ≤ n+1) i.isLt) le_rfl)
    (EventuallyEq.fun_comp h (entropy γ)))]

private theorem entropy_rep (hg : 1 < γ) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : Profile, Near 1 p ρ f →
      ∃ u : Profile, SliceEq 1 f u ∧ (∀ x, u x ∈ closedBall p ρ) ∧
        BoundedVariationOn (entropy γ ∘ u) (Ioo 0 1) ∧
        (eVariationOn (entropy γ ∘ u) (Ioo 0 1)).toReal ≤ D := by
  obtain ⟨K,hK⟩ := ((entropy_smooth hg).mono hk).exists_lipschitzOnWith
    (by decide) (convex_closedBall p ρ) (isCompact_closedBall p ρ)
  refine ⟨(K:ℝ)*(2*ρ),by positivity,?_⟩
  intro f hf
  obtain ⟨u,he,a,ha,ha',hu,hv⟩ := near_rep hr hr hf
  have hb (x) : u x ∈ closedBall p ρ := by
    rw [mem_closedBall,dist_eq_norm]
    exact (hu x).trans ha'
  have ht : eVariationOn (entropy γ ∘ u) (Ioo 0 1) ≤ ENNReal.ofReal ((K:ℝ)*(2*ρ)) := by
    rw [ENNReal.ofReal_mul K.coe_nonneg,ENNReal.ofReal_coe_nnreal]
    exact (hK.comp_eVariationOn_le (show MapsTo u (Ioo 0 1) (closedBall p ρ)
      from fun x _ => hb x)).trans
      (mul_le_mul_right (hv.trans (ENNReal.ofReal_le_ofReal (by linarith))) _)
  refine ⟨u,he,hb,ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht,?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem contact_lip (hg : 1 < γ) (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hv : 0 ≤ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ closedBall p ρ, ∀ s : ℝ, |s - entropy γ u| ≤ V →
      ‖gasState γ (log (pressure γ u)) (u 1) s - u‖ ≤ C * |s - entropy γ u| := by
  let F := fun z : (ℝ × ℝ) × ℝ => gasState γ z.1.1 z.1.2 z.2
  let G := fun u : State => ((log (pressure γ u),u 1),entropy γ u)
  have ht : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ =>
      triple (gasTau γ z.1.1 z.2) z.1.2 (exp z.1.1)) := by
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    · exact ((contDiff_snd.sub contDiff_fst.fst).div_const γ).exp
    · exact contDiff_fst.snd
    · exact contDiff_fst.fst.exp
  have hF : ContDiff ℝ 1 F := ((conserved_smooth γ).of_le (by decide)).comp ht
  have hG : ContinuousOn G (closedBall p ρ) := by
    have hq := ((pressure_smooth γ).log (fun _ h => h.2.ne')).continuousOn
    have hw := (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).continuous
    exact ((hq.mono hk).prodMk hw.continuousOn).prodMk ((entropy_smooth hg).continuousOn.mono hk)
  obtain ⟨M,hM⟩ := (isCompact_closedBall p ρ).exists_bound_of_continuousOn hG
  obtain ⟨K,hK⟩ := hF.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall 0 (M+V)) (isCompact_closedBall 0 (M+V))
  refine ⟨K,K.coe_nonneg,?_⟩
  intro u hu s hs
  let x := ((log (pressure γ u),u 1),s)
  have hd : ‖x - G u‖ = |s - entropy γ u| := by
    simp [x,G,Prod.norm_def]
  have hx : x ∈ closedBall 0 (M+V) := by
    rw [mem_closedBall,dist_zero_right]
    exact (norm_le_norm_sub_add x (G u)).trans
      ((add_le_add (hd.le.trans hs) (hM u hu)).trans_eq (add_comm _ _))
  have hy : G u ∈ closedBall 0 (M+V) := by
    rw [mem_closedBall,dist_zero_right]
    exact (hM u hu).trans (le_add_of_nonneg_right hv)
  have he : F (G u) = u := gasState_surj hg (hk hu)
  have H := hK.norm_sub_le hx hy
  rw [he,hd] at H
  exact H

/-- The reverse trace g itself is the second proxy. Change just the
entropy on the forward side. The constant is independent of the mesh,
the two endpoints and the pressures and velocities of the contacts. -/
theorem sampled_contact (hg : 1 < γ) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {f g : Profile}, 0 < n →
      Near 1 p ρ f → Near 1 p ρ g → StationaryTrace γ f → StationaryTrace γ g →
      adjacent (midSamples n (entropy γ ∘ g)) = adjacent (midSamples n (entropy γ ∘ f)) →
      ∃ (a : ℝ) (A : Profile),
        (∀ i : Fin (n+1), midSamples n (entropy γ ∘ g) i + a =
          midSamples n (entropy γ ∘ f) i) ∧
        (∫ x, |entropy γ (g x) + a - entropy γ (f x)| ∂dx 1) ≤ C/(n+1:ℝ) ∧
        Integrable A (dx 1) ∧ ContactMatch γ 1 A g ∧ l1 1 A f ≤ C/(n+1:ℝ) := by
  obtain ⟨D,hD,rep⟩ := entropy_rep hg hr hk
  let V := D+D
  have hv : 0 ≤ V := add_nonneg hD hD
  obtain ⟨K,hK,lip⟩ := contact_lip hg hk hv
  refine ⟨V+K*V,by positivity,?_⟩
  intro n f g hn hf hgr hf₀ hg₀ he
  obtain ⟨u,hfu,hu,ho,ho'⟩ := rep f hf
  obtain ⟨w,hgw,_,hs,hs'⟩ := rep g hgr
  have hf' := sample_congr (γ := γ) hn hfu
  have hg' := sample_congr (γ := γ) hn hgw
  rw [hg',hf'] at he
  obtain ⟨a,ha,ha',hi⟩ := sampled_shift hn hs ho (add_le_add hs' ho') he
  obtain ⟨P,v,hpv⟩ := hf₀
  obtain ⟨Q,b,hqb⟩ := hg₀
  let S (x : ℝ) := entropy γ (w x)+a
  let A (x : ℝ) := gasState γ (log P) v (S x)
  let d (x : ℝ) := |S x - entropy γ (u x)|
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  have hS : Integrable S (dx 1) :=
    (bv_unit_integrable hs).add (integrable_const a)
  have hd : Integrable d (dx 1) := (hS.sub (bv_unit_integrable ho)).abs
  have hd' : (∫ x, d x ∂dx 1) ≤ V/(n+1:ℝ) := hi
  have hbound : ∀ᵐ x ∂dx 1, ‖A x - f x‖ ≤ K*d x := by
    filter_upwards [hfu,hpv,ae_restrict_mem (μ := volume) (measurableSet_Ioo
      (a := (0:ℝ)) (b := 1))] with x hx hx' hx''
    have H := lip _ (hu x) (S x) (ha' x hx'')
    rw [← hx,hx'.1,hx'.2] at H
    simpa only [d,A,hx] using H
  have hc : Continuous (gasState γ (log P) v) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (gasState_deriv (hasDerivAt_const x (log P)) (hasDerivAt_const x v)
      (hasDerivAt_id' x) γ).continuousAt
  have hA : Integrable A (dx 1) := by
    refine ((hd.const_mul K).add hf.1.norm).mono'
      (hc.comp_aestronglyMeasurable hS.aestronglyMeasurable) ?_
    filter_upwards [hbound] with x hx
    exact (norm_le_norm_sub_add (A x) (f x)).trans (add_le_add hx le_rfl)
  refine ⟨a,A,?_,?_,hA,?_,?_⟩
  · rw [hg',hf']
    exact ha
  · have eq : (fun x => |entropy γ (g x)+a-entropy γ (f x)|) =ᵐ[dx 1] d := by
      filter_upwards [hfu,hgw] with x h₁ h₂
      rw [h₁,h₂]

    rw [integral_congr_ae eq]
    exact hd'.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hK hv))
      (by positivity))
  · refine ⟨exp (log P),Q,v,b,a,?_⟩
    filter_upwards [hgw,hqb] with x hx hx'
    dsimp only [A,S]
    rw [gasState_pressure hg,gasState_entropy hg,← hx]
    exact ⟨rfl,hx'.1,rfl,hx'.2,by ring⟩
  · unfold l1
    refine (integral_mono_ae (hA.sub hf.1).norm (hd.const_mul K) hbound).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hd' hK).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hv) (by positivity)

theorem sampled_contacts (hg : 1 < γ) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) {m : ℕ → ℕ}
    (hn : ∀ i, 0 < m i) (hm : Tendsto m atTop atTop)
    {f g : ℕ → Profile} (hf : ∀ i, Near 1 p ρ (f i)) (hs : ∀ i, Near 1 p ρ (g i))
    (hf₀ : ∀ i, StationaryTrace γ (f i)) (hg₀ : ∀ i, StationaryTrace γ (g i))
    (he : ∀ i, adjacent (midSamples (m i) (entropy γ ∘ g i)) =
      adjacent (midSamples (m i) (entropy γ ∘ f i))) :
    ∃ A B : ℕ → Profile, (∀ i, Integrable (A i) (dx 1) ∧ Integrable (B i) (dx 1) ∧
        ContactMatch γ 1 (A i) (B i)) ∧
      Tendsto (fun i => l1 1 (A i) (f i)) atTop (𝓝 0) ∧
      Tendsto (fun i => l1 1 (B i) (g i)) atTop (𝓝 0) := by
  obtain ⟨C,_,H⟩ := sampled_contact hg hr hk
  choose a A ha using fun i => H (hn i) (hf i) (hs i) (hf₀ i) (hg₀ i) (he i)
  refine ⟨A,g,fun i => ⟨(ha i).2.2.1,(hs i).1,(ha i).2.2.2.1⟩,?_,?_⟩
  · have ht : Tendsto (fun i => (m i:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
        (tendsto_natCast_atTop_atTop.comp hm)
    exact squeeze_zero (fun i => l1_nonneg _ _ _) (fun i => (ha i).2.2.2.2)
      ((tendsto_const_nhds (x := C)).div_atTop ht)
  · simp [l1]

end Glass.New12

#print axioms Glass.New12.sampled_shift
#print axioms Glass.New12.sampled_contact
#print axioms Glass.New12.sampled_contacts

open MeasureTheory Set Filter Metric Real
open scoped Topology
namespace Glass.New12
variable {γ ρ V : ℝ} {p : State} {m : ℕ → ℕ}

theorem sampled_shift_limit (hn : ∀ i, 0 < m i) (hm : Tendsto m atTop atTop)
    {star out : ℕ → ℝ → ℝ}
    (hs : ∀ i, BoundedVariationOn (star i) (Ioo 0 1))
    (ho : ∀ i, BoundedVariationOn (out i) (Ioo 0 1))
    (hv : ∀ i, (eVariationOn (star i) (Ioo 0 1)).toReal +
      (eVariationOn (out i) (Ioo 0 1)).toReal ≤ V)
    (he : ∀ i, adjacent (midSamples (m i) (star i)) = adjacent (midSamples (m i) (out i))) :
    ∃ a : ℕ → ℝ, (∀ i, ∀ j : Fin (m i+1),
      midSamples (m i) (star i) j + a i = midSamples (m i) (out i) j) ∧
      Tendsto (fun i => ∫ x in Ioo (0:ℝ) 1, |star i x + a i - out i x|) atTop (𝓝 0) := by
  choose a ha using fun i => sampled_shift (hn i) (hs i) (ho i) (hv i) (he i)
  have ht : Tendsto (fun i => (m i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hm)
  exact ⟨a,fun i => (ha i).1,squeeze_zero (fun i => integral_nonneg fun _ => abs_nonneg _)
    (fun i => (ha i).2.2) ((tendsto_const_nhds (x := V)).div_atTop ht)⟩

/-- The profile appearing in a gas-state formula may be any representative. -/
theorem gas_samples {n : ℕ} (hg : 1 < γ) (hn : 0 < n)
    {f : Profile} {q v : ℝ} {S : ℝ → ℝ}
    (hf : SliceEq 1 f (fun x => gasState γ q v (S x))) :
    StationaryTrace γ f ∧ midSamples n (entropy γ ∘ f) = midSamples n S := by
  constructor
  · refine ⟨exp q,v,?_⟩
    filter_upwards [hf] with x hx
    rw [hx,gasState_pressure hg]
    exact ⟨rfl,rfl⟩
  · rw [sample_congr (γ := γ) hn hf]
    exact congrArg (midSamples n) (funext fun x => gasState_entropy hg q v (S x))

/-- Sampling can be carried out before a final approximation of each trace.
The two L¹ approximation costs are added separately. -/
theorem sampled_gas_contacts (hg : 1 < γ) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hn : ∀ i, 0 < m i) (hm : Tendsto m atTop atTop)
    {f g F G : ℕ → Profile}
    (hf : ∀ i, Near 1 p ρ (f i)) (hs : ∀ i, Near 1 p ρ (g i))
    {out star : ℕ → ℝ → ℝ}
    (hf₀ : ∀ i, ∃ q v : ℝ, SliceEq 1 (f i) (fun x => gasState γ q v (out i x)))
    (hg₀ : ∀ i, ∃ q v : ℝ, SliceEq 1 (g i) (fun x => gasState γ q v (star i x)))
    (he : ∀ i, adjacent (midSamples (m i) (star i)) = adjacent (midSamples (m i) (out i)))
    (hi : ∀ i, Integrable (F i) (dx 1)) (hj : ∀ i, Integrable (G i) (dx 1))
    (hF : Tendsto (fun i => l1 1 (f i) (F i)) atTop (𝓝 0))
    (hG : Tendsto (fun i => l1 1 (g i) (G i)) atTop (𝓝 0)) :
    ∃ A B : ℕ → Profile, (∀ i, Integrable (A i) (dx 1) ∧ Integrable (B i) (dx 1) ∧
        ContactMatch γ 1 (A i) (B i)) ∧
      Tendsto (fun i => l1 1 (A i) (F i)) atTop (𝓝 0) ∧
      Tendsto (fun i => l1 1 (B i) (G i)) atTop (𝓝 0) := by
  choose q v hq using hf₀
  choose r w hw using hg₀
  have u i := gas_samples hg (hn i) (hq i)
  have z i := gas_samples hg (hn i) (hw i)
  have h i : adjacent (midSamples (m i) (entropy γ ∘ g i)) =
      adjacent (midSamples (m i) (entropy γ ∘ f i)) := by rw [(z i).2,(u i).2,he i]
  obtain ⟨A,B,hAB,ha,hb⟩ :=
    sampled_contacts hg hr hk hn hm hf hs (fun i => (u i).1) (fun i => (z i).1) h
  refine ⟨A,B,hAB,?_,?_⟩
  · exact squeeze_zero (fun _ => l1_nonneg _ _ _)
      (fun i => l1_tri (hAB i).1 (hf i).1 (hi i)) (by simpa only [zero_add] using ha.add hF)
  · exact squeeze_zero (fun _ => l1_nonneg _ _ _)
      (fun i => l1_tri (hAB i).2.1 (hs i).1 (hj i)) (by simpa only [zero_add] using hb.add hG)

end Glass.New12

#print axioms Glass.New12.sampled_shift_limit
#print axioms Glass.New12.gas_samples
#print axioms Glass.New12.sampled_gas_contacts
