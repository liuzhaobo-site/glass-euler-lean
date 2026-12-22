import Pairing12
import Limit12
import Paper.Sections.TransportBudget
import Paper.Sections.RunIntegrable

/-! Signed transport pairing of §9.2. N below indexes mesh refinement,
independently of n (the old record's inert index) and the principal count.
We specialize the wave estimates in Paper.Sections to a general initial
budget and the stationary and moving data of Pairing12. No generation law
or dyadic bound on the strengths is used. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {H t w γ V : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

variable {T₀ W₀ D₀ : ℝ}

/-- Window and stationary estimates from §§8–9 remain explicit inputs. -/
structure TransportGeometry (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H)
    (H₀ : ℝ → ℝ) (S : Finset κ) (V W₀ D₀ : ℝ) : Prop where
  signs : ∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0
  starts : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → meshWidth 0 N < |F.d.X i 0 - F.d.X j 0|
  gaps : MeshGaps F H₀ S
  principal : PrincipalMotion γ F S
  waves : WaveMotion γ F H₀
  ordinary : OrdinarySpeed γ F S
  window : OrdinaryWindow F S W₀ V
  stationary : F.k.total H ≤ D₀*V^3

namespace Signed
private theorem wave_flux_continuous {p : State} (hg : 1 < γ) (hv : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (ht : t ∈ Icc 0 H) {ψ : Test} (hψ : UnitTest 1 H ψ) (i : Fin L) :
    Continuous (waveFlux γ F t ψ i) := by
  have hc : Continuous (fun x => ψ (t,x)) :=
    hψ.1.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hz : Continuous (trialZ γ F.U t) := continuous_iff_continuousAt.mpr fun x =>
    (hv.spatial t ht x).continuousAt
  refine ((F.a.label_spec ht i).1.mul hc).smul ?_
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have he := frozenTerm_smooth hg (x := (trialZ γ F.U t x,F.R t (la i),F.v t (la i)))
    (exp_pos _).ne' (exp_pos _).ne'
  exact he.continuousAt.comp (f := fun y => (trialZ γ F.U t y,F.R t (la i),F.v t (la i)))
    (hz.continuousAt.prodMk continuousAt_const)

private theorem wave_flux_interval {p : State} (hg : 1 < γ) (hv : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16)) (ht : t ∈ Icc 0 H)
    (hs : SharedSpeed F.a H₀ w) (hφ : IsLeafKernel φ)
    (hf : ∀ i, F.a.φ i = leafShape φ (w^5)) (l : Fin L)
    {ψ : Test} (hψ : UnitTest 1 H ψ) :
    let I := waveGroup F.a H₀ w t l
    (∑ i : I, ∫ x in Ioo (0:ℝ) 1, waveFlux γ F t ψ i x) =
      ∫ x in waveLeft F.a H₀ w t l..waveRight F.a H₀ w t l,
        ∑ i : I, waveFlux γ F t ψ i x := by
  intro I
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (wave_flux_continuous hg hv ht hψ i.val).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hab := sub_nonneg.mp (wave_width hc hw ht hs l).1
  rw [intervalIntegral.integral_of_le hab]
  have he (x : ℝ) (hx : x ∉ Ioo (0:ℝ) 1) : ψ (t,x) = 0 := by
    by_contra h
    exact hx (hψ.1.2.2 (subset_tsupport ψ h)).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [waveFlux,he x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [waveFlux,wave_support hc hw.1 hφ hf i hx])]

private theorem wave_speed_difference {p : State} {V J : ℝ} (hg : 1 < γ)
    (hv : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hs : SharedSpeed F.a H₀ (meshWidth 0 N))
    (sys : TrialSystem γ H V J p F.U F.A (bandsQ F.a F.d F.k) F.v F.R)
    (hV : 2*V ≤ 1/2) (hm : WaveMotion γ F H₀) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ l,
      |waveReference γ F H₀ t l| ≤ 6 ∧
      ∀ i : waveGroup F.a H₀ (meshWidth 0 N) t l,
        |F.v t (la i) - waveReference γ F H₀ t l| ≤
          4*(sweptCost F.a F.d (meshWidth 0 N) t + sweptCost F.a F.k (meshWidth 0 N) t) := by
  filter_upwards [hm,ae_restrict_mem measurableSet_Icc] with s he ht
  intro l
  have he₁ := (sys.correction_bound hg hV ht (precedingWaves F.a H₀ (meshWidth 0 N) s l)).trans
    (hV.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have he₂ := (hv.transverse_correction hg ht (precedingWaves F.a H₀ (meshWidth 0 N) s l)).trans
    (swept_cover_pair F.a F.d F.k ht (preceding_measurable _ _ _ _ l)
      (preceding_cover hc hw ht hs l))
  have hh (i : waveGroup F.a H₀ (meshWidth 0 N) s l) :=
    corrected_reference (sys.speed s ht (la i)) (he l i) he₁ he₂
  exact ⟨(hh ⟨l,(group_equivalence hc hw.1 _ _).refl l⟩).1,fun i => (hh i).2⟩


/-- Combine class cancellation, the swept transverse mass bound and
the integrated cut gap estimate before taking a norm over all classes. -/
theorem rightward (hT₀ : 0 < T₀) (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ V ∈ Ioc (0:ℝ) ε,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {φ : ℝ → ℝ} {S : Finset κ}
      {y : ν → ℝ} {r : Fin (10*N) ≃ ν},
      FiniteRun γ V T₀ F H₀ φ r S y → TransportGeometry γ F H₀ S V W₀ D₀ →
      let w := meshWidth 0 N
      ∃ E : ℝ → ℝ, IntegrableOn E (Icc 0 H) ∧
        (∫ t in (0:ℝ)..H, E t) ≤ K * (w*V + w*V^2 + √w*V^3) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ ψ : Test, UnitTest 1 H ψ →
          ‖∑ i, ∫ x in Ioo (0:ℝ) 1, waveFlux γ F t ψ i x‖ ≤ E t := by
  obtain ⟨K,hK,hL⟩ := label_bounds hg
  let B := max K 6
  have hB : 0 < B := hK.trans_le (le_max_left _ _)
  let P := stateMatrix γ (reference γ)
  obtain ⟨δ,C,hδ,hC,hf⟩ := principal_cost (P := P) hg (exp_pos _).ne' (exp_pos _).ne' hB
  obtain ⟨η,hη,hz⟩ := trial_matrix_small hg hH (reference γ) hδ
  obtain ⟨α,hα,hsys⟩ := spend_threshold γ hT₀
  obtain ⟨A,hA,hcut⟩ := cut_bound hg hc
  refine ⟨min (min α (1/4)) (min (δ/2) η), C*(2*H+20+A), by positivity,by positivity,?_⟩
  intro V hv κ ν _ _ L N n F φ S y r f g w
  obtain ⟨hu,hd⟩ := le_min_iff.mp hv.2
  obtain ⟨ha,hb'⟩ := le_min_iff.mp hu
  obtain ⟨hd',he⟩ := le_min_iff.mp hd
  obtain ⟨_,hbands,hmax⟩ := f.bounds hH hv.1 hT₀ (hsys V ⟨hv.1,ha⟩)
  have sys := f.motion.preliminary (right_mem_Icc.mpr hH) hv.1 hmax
  have hV : 2*V ≤ 1/2 := by linarith only [hb']
  have hnear := hz V ⟨hv.1.le,he⟩ sys
  have hw := f.plan.small
  have hs := f.speed
  have hgap := g.gaps
  have hφ := f.plan.kernel
  have hshape := fun i => (f.plan.left i).2
  obtain ⟨_,_,hi,hd⟩ := hcut w hw.1 V H (by linarith only [hV]) hH
    (orderedGap (fun i => F.a.X i 0)) F.a hbands.ta
  obtain ⟨hie,hbe⟩ := wave_sum_integral hH hC hA hv.1.le hw hs
    hbands.ta hbands.td hbands.tk hi hd
  refine ⟨waveSumCost γ F H₀ C,by rwa [integrableOn_Icc_iff_integrableOn_Ioo],?_,?_⟩
  · rw [intervalIntegral.integral_of_le hH,integral_Ioc_eq_integral_Ioo]
    exact hbe
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    wave_speed_difference hg f.motion hc hw hs sys hV g.waves] with t ht hspeed
  intro ψ hψ
  apply wave_sum hc hw.1 ht hC.le f.generators
  intro l
  let E := sweptCost F.a F.d w t + sweptCost F.a F.k w t
  let m := waveMass F.a H₀ w t l
  let I := waveGroup F.a H₀ w t l
  let A := waveLeft F.a H₀ w t l
  let D := waveRight F.a H₀ w t l
  let u := F.U t A
  let τ := fun x => bandDensity F.d.X F.d.m F.d.φ t x + bandDensity F.k.X F.k.m F.k.φ t x
  have hw' := wave_width hc hw ht hs l
  have hab : A ≤ D := sub_nonneg.mp hw'.1
  obtain ⟨hmass,hfield,hlabels⟩ := wave_parameters (F := F) sys
    (by linarith only [hV]) ht H₀ w l
  have hmd : m ≤ δ := hmass.2.trans (by linarith only [hd'])
  have hR (e) : ‖F.R t e‖ ≤ B := (hL _ (hlabels e)).1.trans (le_max_left _ _)
  have htest : Continuous (fun x => ψ (t,x)) :=
    hψ.1.1.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨hleaf,hq⟩ := wave_density hc hw ht hs hφ hshape l
  obtain ⟨hr,hτ⟩ := wave_continuity F ht
  have h := hf (-1) (Or.inl rfl) (log (pressure γ u)) (u 1) (entropy γ u) A D m w
    hab hmd (Finset.univ : Finset I) (fun i x => F.a.labelDensity t x i)
    (fun x => ψ (t,x)) (fun i _ => (F.a.label_spec ht i).1) hq htest.continuousOn
    (trialZ γ F.U t) (fun i => F.R t (la i)) (fun i => F.v t (la i)) (runR F t) τ
    hr.continuousOn hτ.continuousOn (fun x _ => sys.spatial t ht x) rfl
  simp only [neg_neg,one_mul] at h
  have h₀ : |waveReference γ F H₀ t l| ≤ B := (hspeed l).1.trans (le_max_right _ _)
  have h₁ := h ((hL _ hfield).1.trans (le_max_left _ _)) h₀
    (fun i _ => ⟨hR _,(sys.speed t ht _).trans
      (show 2 ≤ B from le_trans (by norm_num : (2:ℝ) ≤ 6) (le_max_right _ _))⟩) (by
      intro x hx
      have hl : |ψ (t,x)-ψ (t,A)| ≤ w := (hψ.space_lip t x A).trans (by
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
        exact (sub_le_sub hx.2 le_rfl).trans hw'.2)
      exact ⟨fun i _ => F.a.density_pos ht x i,hψ.2.1 _,hl,hnear t ht x,
        add_nonneg (F.d.density_nonneg t ht x) (F.k.density_nonneg t ht x),
        wave_matrix hc hw ht hs hgap hφ hshape hR l _ hx⟩)
  have hτ' : (∫ x in A..D, τ x) ≤ E := by
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
    exact swept_cover_pair F.a F.d F.k ht measurableSet_Icc (wave_cover hc hw ht hs l)
  rw [wave_flux_interval hg f.motion hc hw ht hs hφ hshape l hψ]
  refine h₁.trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hτ' hmass.1)) ?_) hC.le)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hleaf i]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((hspeed l).2 i)) (F.a.pos i t ht)


section
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {H γ V : ℝ} {N n : ℕ} {F : MeshRun ι κ ν N n H} {S : Finset κ}
    {p : State} {c : ν → ℝ} {φ : ℝ → ℝ}

private theorem principal_mix (q : Labels ι κ ν → ℝ) (R : Labels ι κ ν → GasMatrix)
    (e : Fin (Fintype.card κ) ≃ κ) (g : Fin (Fintype.card (ι ⊕ ν)) ≃ (ι ⊕ ν)) :
    mixR q R =
      mixR (fun i => q (ld (e i))) (fun i => R (ld (e i))) +
      mixR (fun i => q (Sum.elim la lk (g i))) (fun i => R (Sum.elim la lk (g i))) := by
  unfold mixR
  rw [e.sum_comp (fun i => q (ld i) • R (ld i)),
    g.sum_comp (fun i => q (Sum.elim la lk i) • R (Sum.elim la lk i))]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, la, ld, lk]
  ac_rfl

private theorem principal_edge
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hs : Shapes F.a F.d F.k c φ (meshWidth 0 N))
    (hb : TrialBand.BandBounds F.a F.d F.k V) {t : ℝ} (ht : t ∈ Icc 0 H)
    (i j : κ) (hgap : 2*(meshWidth 0 N)^5 ≤ F.d.X j t - F.d.X i t) :
    let Y := fun a => F.d.X a t - (meshWidth 0 N)^5
    let v := fun a => (-1)*waveModulus γ (-1) (F.U t (Y a)) (F.d.m a t) 0
    EdgeEvolution γ (-1) V (Y i) (Y j) (v i) (v j) (fun x =>
      bandDensity F.a.X F.a.m F.a.φ t x + bandDensity F.k.X F.k.m F.k.φ t x) := by
  intro Y v
  let e := (Fintype.equivFin κ).symm
  let g := (Fintype.equivFin (ι ⊕ ν)).symm
  let z : (ι ⊕ ν) → Labels ι κ ν := Sum.elim la lk
  let q := bandsQ F.a F.d F.k t
  have hR (s : ι ⊕ ν) : SpeedLabel γ V (F.R t (z s)) := by
    rcases s with l | r
    · exact Or.inr ⟨1,Or.inl rfl,_,Icc_subset_Icc_right
        ((F.a.before_total ht).trans hb.ta) (hm.left t ht l).1,(hm.left t ht l).2⟩
    exact Or.inl (hm.fixed t ht r).1
  refine ⟨Fintype.card κ,Fintype.card (ι ⊕ ν),Y i,(meshWidth 0 N)^5,φ,
    fun a => F.m t (ld (e a)),fun a => F.d.m (e a) t,fun a => F.d.X (e a) t,
    {e.symm i},fun a => q (z (g a)),fun a => F.R t (z (g a)),F.U t,F.d.m j t,0,0,
    le_rfl,hs.kernel,pow_pos hs.small.1 _,?_,fun a => F.d.pos (e a) t ht,?_,
    fun a => hR (g a),fun a => (bandsQ_spec F.a F.d F.k ht (z (g a))).1,
    fun a => (bandsQ_spec F.a F.d F.k ht (z (g a))).2.1,?_,?_,
    F.d.pos j t ht,by simp,?_,rfl⟩
  · exact fun a => Icc_subset_Icc_right ((F.d.before_total ht).trans hb.td)
      (hm.right t ht (e a)).1
  · intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    simp only [e.apply_symm_apply,Y]
    exact ⟨le_rfl,by linarith only [hgap]⟩
  · intro x
    rw [g.sum_comp (fun i => q (z i) x),Fintype.sum_sum_type]
    rfl
  · intro x
    have hsp := hm.spatial t ht x
    rw [principal_mix _ _ e g] at hsp
    have hq (a : κ) : bandsQ F.a F.d F.k t (ld a) x =
        F.d.m a t * leafShape φ ((meshWidth 0 N)^5) (x - F.d.X a t) := by
      rw [← (hs.right a).2]
      rfl
    simp only [hq,fun a => (hm.right t ht a).2] at hsp
    simpa only [speedMix,neg_neg] using hsp
  · simp only [v,Finset.sum_singleton,e.apply_symm_apply]

private theorem principal_edges (he : PrincipalMotion γ F S)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hs : Shapes F.a F.d F.k c φ (meshWidth 0 N))
    (hb : TrialBand.BandBounds F.a F.d F.k V) : PrincipalEdges γ F S V := by
  intro i j _
  filter_upwards [he i,he j,(hs.right i).1,(hs.right j).1,
    ae_restrict_mem measurableSet_Icc] with t hi hj hbi hbj ht
  intro hgap
  let v (l : κ) := (-1)*waveModulus γ (-1)
    (F.U t (F.d.X l t - (meshWidth 0 N)^5)) (F.d.m l t) 0
  have hvi : HasDerivAt (F.d.X i) (v i) t := by
    simpa only [v,waveModulus,neg_zero,exp_zero,mul_one,one_mul,neg_mul] using hi
  have hvj : HasDerivAt (F.d.X j) (v j) t := by
    simpa only [v,waveModulus,neg_zero,exp_zero,mul_one,one_mul,neg_mul] using hj
  refine ⟨v i,v j,hvi,hvj,?_,?_,principal_edge hm hs hb ht i j hgap⟩
  · obtain ⟨u,hu,hu'⟩ := hbi
    rw [hvi.unique hu']
    exact abs_le.mpr (by constructor <;> linarith only [(abs_lt.mp hu).1,(abs_lt.mp hu).2])
  · obtain ⟨u,hu,hu'⟩ := hbj
    rw [hvj.unique hu']
    exact abs_le.mpr (by constructor <;> linarith only [(abs_lt.mp hu).1,(abs_lt.mp hu).2])


end
private theorem d_leaf_space {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
    {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ} {t : ℝ}
    (h₀ : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → meshWidth 0 N < |F.d.X a 0 - F.d.X b 0|)
    (hs : ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
      (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t) :
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → meshWidth 0 N/2 ≤ |F.d.X i t - F.d.X j t| := by
  have h (i j : S) (hne : i.val ≠ j.val) (hle : F.d.X j 0 ≤ F.d.X i 0) :
      meshWidth 0 N/2 ≤ |F.d.X i t - F.d.X j t| := by
    have he := h₀ i i.property j j.property hne
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at he
    exact le_trans (by linarith only [he,hs j i hle] :
      meshWidth 0 N/2 ≤ F.d.X i t - F.d.X j t) (le_abs_self _)
  intro i hi j hj he
  rcases le_total (F.d.X j 0) (F.d.X i 0) with hle|hle
  · exact h ⟨i,hi⟩ ⟨j,hj⟩ he hle
  rw [abs_sub_comm]
  exact h ⟨j,hj⟩ ⟨i,hi⟩ he.symm hle


/-- Estimate all principal labels from initial spacing. Half-gap
retention follows from the moving edge law and the transverse budget. -/
theorem principals (hT₀ : 0 < T₀) (hg : 1 < γ) (hH : 0 ≤ H) (H₀ : ℝ → ℝ) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ V ∈ Ioc (0:ℝ) ε,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {φ : ℝ → ℝ} {S : Finset κ}
      {y : ν → ℝ} {r : Fin (10*N) ≃ ν},
      FiniteRun γ V T₀ F H₀ φ r S y → TransportGeometry γ F H₀ S V W₀ D₀ →
      let w := meshWidth 0 N
      ∃ E : ℝ → ℝ, IntegrableOn E (Icc 0 H) ∧
        (∫ t in (0:ℝ)..H, E t) ≤ K*(w*V + w*V^2) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ ψ : Test, UnitTest 1 H ψ →
          ‖∑ i ∈ S, ∫ x in Ioo (0:ℝ) 1, (F.d.labelDensity t x i * ψ (t,x)) •
            frozenTerm γ (trialZ γ F.U t x) (F.R t (ld i)) (F.v t (ld i))‖ ≤ E t := by
  let P := stateMatrix γ (reference γ)
  obtain ⟨K,hK,hfields⟩ := label_bounds hg
  let B := max K 2
  have hB : 0 < B := hK.trans_le (le_max_left _ _)
  obtain ⟨δ,C,hδ,hC,hf⟩ := d_leaf_singleton hg (P := P)
    (show 0 < P 0 0 from exp_pos _).ne' (show 0 < P 2 2 from exp_pos _).ne' hB
  obtain ⟨α,hα,hsmall⟩ := trial_matrix_small hg hH (reference γ) hδ
  obtain ⟨β,hβ,htrib⟩ := spend_threshold γ hT₀
  let η := min α (min β (min (δ/2) (1/24)))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,C*(2*H+32),hη,by positivity,?_⟩
  intro V hv κ ν _ _ L N n F φ S y r f g w
  obtain ⟨hα',hβ',hδ',hη'⟩ : V ≤ α ∧ V ≤ β ∧ V ≤ δ/2 ∧ V ≤ 1/24 := by
    simpa only [η,le_min_iff] using hv.2
  obtain ⟨_,hbands,htot⟩ := f.bounds hH hv.1 hT₀ (htrib V ⟨hv.1,hβ'⟩)
  have hsys := f.motion.preliminary (right_mem_Icc.mpr hH) hv.1 htot
  have hnear := hsmall V ⟨hv.1.le,hα'⟩ hsys
  have hfield := hsys.fields (by linarith only [hη']) (fun M h => (hfields M h).1)
  have hstart := g.starts
  have hp := g.principal
  have he := g.gaps
  have hgen := f.generators
  have hflow := f.centers
  have hsep := (principal_edges hp f.motion f.plan hbands).separated hg hH hη' hbands.ta hbands.tk
    f.plan.small hstart
  obtain ⟨E,hi,hu,ha⟩ := d_leaf_sum_majorant F.a F.d F.k S hH hv.1.le f.plan.small
    f.plan.kernel (fun i => (f.plan.right i).2) hbands
  refine ⟨fun t => C*E t,hi.const_mul _,?_,?_⟩
  · rw [intervalIntegral.integral_const_mul,mul_assoc C]
    exact mul_le_mul_of_nonneg_left hu hC.le
  have hvel : ∀ᵐ t ∂dx H, ∀ i : S, let z := F.U t (F.d.X i t - w^5)
      F.v t (ld i) = -acousticC γ (log (pressure γ z)) (entropy γ z) * chi γ (-F.d.m i t) := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [hflow,ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hp i)]
      with t hc ht
    exact (hc.2 i).unique ht
  rw [← restrict_Ioo_eq_restrict_Icc] at ha ⊢
  filter_upwards [hvel,ae_restrict_mem measurableSet_Ioo,ha] with t hvel' ht' htE
  intro ψ hψ
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left htE hC.le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have ht : t ∈ Icc 0 H := Ioo_subset_Icc_self ht'
  have hfB (e) : ‖F.R t e‖ ≤ B := (hfield t ht e).trans (le_max_left _ _)
  have hspace := d_leaf_space (F := F) hstart (hsep t ht)
  have hw : 0 < w := f.plan.small.1
  have hw₅ : 0 < w^5 := pow_pos hw _
  have hpow : w^5 ≤ w*(1/16)^4 := by
    rw [show w^5 = w*w^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le f.plan.small.2 4) hw.le
  have hcont : Continuous (runR F t) := continuous_finsetSum _ fun e _ =>
    (bandsQ_spec F.a F.d F.k ht e).1.smul continuous_const
  let τ := fun x => bandDensity F.a.X F.a.m F.a.φ t x + bandDensity F.k.X F.k.m F.k.φ t x
  have hτ : Continuous τ :=
    (continuous_finsetSum _ (fun i _ => (F.a.label_spec ht i).1)).add
      (continuous_finsetSum _ (fun i _ => (F.k.label_spec ht i).1))
  let a := F.d.X i t - w^5
  let z := F.U t a
  let d := F.d.X i t + w^5
  have hmδ : F.d.m i t ≤ δ := by
    have hu : F.d.m i t ≤ F.d.total t := by
      rw [← F.d.label_mass i]
      exact (Finset.single_le_sum (f := fun j => ∫ x, F.d.labelDensity t x j)
        (fun j _ => integral_nonneg (F.d.density_pos ht · j)) (Finset.mem_univ i)).trans
          (F.d.label_total ht)
    exact hu.trans ((F.d.before_total ht).trans (hbands.td.trans (by linarith only [hδ'])))
  have hq : (∫ x in a..d, F.d.labelDensity t x i) = F.d.m i t := by
    simp only [TrialBand.labelDensity,(f.plan.right i).2]
    exact leaf_enclosed f.plan.kernel hw₅ (y := F.d.X i t) le_rfl le_rfl _
  have hqz (x : ℝ) (hx : x ∉ Ioo a d) : F.d.labelDensity t x i = 0 := by
    have hn : w^5 ≤ |x - F.d.X i t| := by
      by_contra! h
      exact hx (by unfold a d; constructor <;> linarith only [abs_lt.mp h])
    rw [TrialBand.labelDensity,(f.plan.right i).2,leafShape_zero f.plan.kernel hw₅ hn,mul_zero]
  refine hf H t (log (pressure γ z)) (z 1) (entropy γ z) a d (F.d.m i t) w
    (by unfold a d; linarith only [hw₅]) (by unfold a d; linarith only [hpow,hw]) hmδ
    (fun x => F.d.labelDensity t x i) τ ψ (trialZ γ F.U t) (runR F t) _ _
    (F.d.label_spec ht i).1 hq hqz hψ hcont.continuousOn hτ.continuousOn
    (fun x _ => f.motion.spatial t ht x) rfl ?_ (hvel' ⟨i,hi⟩) (hfB _)
    ((f.motion.speed t ht _).trans (le_max_right _ _)) ?_
  · rw [hgen.right t ht i,ite_eq_left hi]
  intro x hx
  refine ⟨F.d.density_pos ht x i,hnear t ht x,
    add_nonneg (F.a.density_nonneg t ht x) (F.k.density_nonneg t ht x),?_⟩
  exact d_leaf_field ht hfB (fun j h => he.d_exclusion f.plan.small ht f.plan.kernel
    (fun j => (f.plan.right j).2) hspace hi hx h)


/-- The ordinary labels may overlap across different launches.
Use the launch share and within-launch spacing, then the local tube
estimate, with no pointwise bound on the number of overlaps. -/
theorem ordinary (hT₀ : 0 < T₀) (hW₀ : 0 < W₀) (hg : 1 < γ) (hH : 0 ≤ H) (H₀ : ℝ → ℝ) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ V ∈ Ioc (0:ℝ) ε,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {φ : ℝ → ℝ} {S : Finset κ}
      {y : ν → ℝ} {r : Fin (10*N) ≃ ν},
      FiniteRun γ V T₀ F H₀ φ r S y → TransportGeometry γ F H₀ S V W₀ D₀ →
      let w := meshWidth 0 N
      ∃ E : ℝ → ℝ, IntegrableOn E (Icc 0 H) ∧
        (∫ t in (0:ℝ)..H, E t) ≤ K*(w*V^2 + √w*V^3) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ ψ : Test, UnitTest 1 H ψ →
          ‖∫ x in Ioo (0:ℝ) 1, ∑ i ∈ Sᶜ, (F.d.labelDensity t x i * ψ (t,x)) •
            frozenTerm γ (trialZ γ F.U t x) (F.R t (ld i)) (F.v t (ld i))‖ ≤ E t := by
  obtain ⟨r,C,hr,hC,hf⟩ := ordinary_cost_slice (H:=H) hg
  obtain ⟨δ,hδ,hz⟩ := trial_matrix_small hg hH (reference γ) hr
  obtain ⟨ρ,hρ,hZ⟩ := trial_matrix_small hg hH (reference γ) one_pos
  obtain ⟨M,hM,hlabels⟩ := label_bounds hg
  obtain ⟨η,hη,hu⟩ := spend_threshold γ hT₀
  let D := W₀
  let P := stateMatrix γ (reference γ)
  let A := 1+‖P‖
  have hD : 0 < D := hW₀
  have hA : 0 < A := by unfold A; positivity
  refine ⟨min (min δ ρ) (min η (1/4)),C*(A*M*(32+2*H*D)),by positivity,by positivity,?_⟩
  intro V hv κ ν _ _ L N n F φ S y r f g w
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hv.2
  obtain ⟨hδ',hρ'⟩ := le_min_iff.mp h₁
  obtain ⟨hη',hv'⟩ := le_min_iff.mp h₂
  obtain ⟨_,hs,hmax⟩ := f.bounds hH hv.1 hT₀ (hu V ⟨hv.1,hη'⟩)
  have sys := f.motion.preliminary (right_mem_Icc.mpr hH) hv.1 hmax
  have hp := f.plan
  have hwindow : OrdinaryWindow F S D V := g.window
  have hbound (t) (ht : t ∈ Icc 0 H) (x) : ‖trialZ γ F.U t x‖ ≤ A :=
    (norm_le_norm_sub_add (trialZ γ F.U t x) P).trans
      (add_le_add_left (hZ V ⟨hv.1.le,hρ'⟩ sys t ht x) _)
  obtain ⟨hi,hb⟩ := paired_ordinary_tube_bound hH g.gaps hp hwindow f.obs f.motion hs
    hA.le hM.le hD.le hbound (sys.fields (by linarith only [hv']) (fun X h => (hlabels X h).1))
  obtain ⟨he,he'⟩ := ordinary_sum_integral hH f.motion hi (Ioo 0 1)
  refine ⟨fun t => C * ordinarySum γ F S (Ioo 0 1) t,he.integrable.const_mul C,?_,
    hf sys f.generators g.ordinary (hz V ⟨hv.1.le,hδ'⟩ sys)⟩
  rw [intervalIntegral.integral_const_mul,mul_assoc C]
  refine mul_le_mul_of_nonneg_left ((he'.trans hb).trans ?_) hC.le
  rw [mul_assoc (A*M)]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ A*M)
  have hw : 0 < w := hp.small.1
  have hn := hv.1
  calc
    _ = 32*(w*V^2) + 2*H*D*(√w*V^3) := by ring
    _ ≤ (32+2*H*D)*(w*V^2) + (32+2*H*D)*(√w*V^3) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (by positivity)) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num))
        (by positivity))
    _ = _ := by ring


/-- After cancellation on each envelope, take absolute values once
per family. The estimate holds uniformly over all unit tests. -/
theorem strip_pairing (hT₀ : 0 < T₀) (hW₀ : 0 < W₀) (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ V ∈ Ioc (0:ℝ) δ,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {φ : ℝ → ℝ} {S : Finset κ}
      {y : ν → ℝ} {r : Fin (10*N) ≃ ν},
      FiniteRun γ V T₀ F H₀ φ r S y → TransportGeometry γ F H₀ S V W₀ D₀ →
      TrialPairings γ H F.U (bandsQ F.a F.d F.k) F.v F.R →
      ∀ i : Fin 3, ∀ ψ : Test, UnitTest 1 H ψ →
        |∫ z in strip 1 H, trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R z i * ψ z| ≤
          K * V * √(meshWidth 0 N) := by
  obtain ⟨α,A,hα,hA,ha⟩ := rightward (W₀ := W₀) (D₀ := D₀) hT₀ hg hH hc
  obtain ⟨β,B,hβ,hB,hb⟩ := principals (W₀ := W₀) (D₀ := D₀) hT₀ hg hH H₀
  obtain ⟨χ,C,hχ,hC,hc'⟩ := ordinary (D₀ := D₀) hT₀ hW₀ hg hH H₀
  refine ⟨min (min α β) (min χ 1),3*A+2*B+2*C,by positivity,by positivity,?_⟩
  intro V hv κ ν _ _ L N n F φ S y r f g hp i ψ hψ
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hv.2
  obtain ⟨hα',hβ'⟩ := le_min_iff.mp h₁
  obtain ⟨hχ',hv'⟩ := le_min_iff.mp h₂
  obtain ⟨Ea,ia,ba,ta⟩ := ha V ⟨hv.1,hα'⟩ f g
  obtain ⟨Ed,id',bd,td⟩ := hb V ⟨hv.1,hβ'⟩ f g
  obtain ⟨Eo,io,bo,to'⟩ := hc' V ⟨hv.1,hχ'⟩ f g
  let E := fun t => Ea t + Ed t + Eo t
  have he : IntegrableOn E (Icc 0 H) := (ia.add id').add io
  have hT := (hp i).2.2
  have hx := strip_mul_continuous hT hψ.1.1.continuous
  have hμ : volume.restrict (strip 1 H) =
      (volume.restrict (Icc (0:ℝ) H)).prod (volume.restrict (Ioo (0:ℝ) 1)) := by
    rw [Measure.volume_eq_prod,strip,← Measure.prod_restrict,restrict_Ioo_eq_restrict_Icc]
  rw [IntegrableOn,hμ] at hx
  refine le_trans (b := ∫ t in (0:ℝ)..H, E t) ?_ ?_
  · rw [hμ,integral_prod _ hx,intervalIntegral.integral_of_le hH,
      ← integral_Icc_eq_integral_Ioc,← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le he.integrable
    filter_upwards [ae_restrict_mem measurableSet_Icc,ta,td,to'] with t ht hta htd hto
    rw [Real.norm_eq_abs]
    exact (transport_sum_slice hg f.motion ht S i hψ).trans
      (add_le_add (add_le_add (hta ψ hψ) (htd ψ hψ)) (hto ψ hψ))
  have hI {f : ℝ → ℝ} (hi : IntegrableOn f (Icc 0 H)) :
      IntervalIntegrable f volume 0 H := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hH]
    exact hi
  unfold E
  rw [intervalIntegral.integral_add ((hI ia).add (hI id')) (hI io),
    intervalIntegral.integral_add (hI ia) (hI id')]
  exact (add_le_add (add_le_add ba bd) bo).trans
    (transport_arithmetic hA hB hC f.plan.small ⟨hv.1.le,hv'⟩)


open Glass.New12
local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

/-- Supply the inputs to the new limiting argument simultaneously.
The additional ordinary remainder e of reverseError is zero because
LaunchSteps gives a quantitative local mass bound. The C¹ test
normalization is fixed before choosing V or the finite family. -/
theorem transport_of_grid {C : ℝ} (hT₀ : 0 < T₀) (hW₀ : 0 < W₀) (hD₀ : 0 < D₀)
    (hg : 1 < γ) (hh : 0 ≤ H) (hc : IsCutProfile H₀)
    (hC : 0 < C) :
    ∃ δ D B K a : ℝ, ∃ dtest : Test → ℝ, 0 < δ ∧ 0 < D ∧ 0 < B ∧ 0 < K ∧
      0 < a ∧ (∀ ψ, 0 < dtest ψ) ∧ ∀ V ∈ Ioc (0:ℝ) δ,
      ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {N k n d : ℕ}
        {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
        {S : Finset κ} {y : ν → ℝ}
        {φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
        {b σ h c G : ℝ},
      σ*b^3 ≤ 1 → FiniteRun γ V T₀ F H₀ φ r S y →
      AssignedGrid γ F H₀ φ r y N z P W b σ C K a h c G →
      TransportGeometry γ F H₀ S V W₀ D₀ →
      TransportTrial γ H V D (B*V) (reverseError (meshWidth 0 k) N 0) (reference γ) F.U ∧
      ∀ i : Fin 3, ∀ ψ : Test, IsTestC1 1 H ψ →
        |∫ z in strip 1 H, trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R z i * ψ z| ≤
          dtest ψ * (B*V*√(meshWidth 0 k)) := by
  have h₀ : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  obtain ⟨α,A,K,a,hα,hA,hK,ha,hcompat⟩ := compatibility_of_grid hT₀ hg hh hc hC
  obtain ⟨β,T,hβ,hT,hpair⟩ := strip_pairing (D₀ := D₀) hT₀ hW₀ hg hh hc
  obtain ⟨ρ,hρ,htrial⟩ := spend_threshold γ hT₀
  obtain ⟨ε,hε,hsmall⟩ := trial_matrix_small hg hh (reference γ) one_pos
  obtain ⟨R,hR,hlabel⟩ := label_bounds hg
  obtain ⟨dtest,hdt,hunit⟩ := test_from_unit 1 H
  let B := max A T
  have hB : 0 < B := hA.trans_le (le_max_left _ _)
  refine ⟨min (min α β) (min ρ (min ε (min (1/4) (1/(4*R))))), D₀,B,K,a,dtest,
    by positivity,hD₀,hB,hK,ha,hdt,?_⟩
  intro V hV κ ν _ _ N k n d F r S y φ z P W b σ h c G hscale f e g
  have hv := hV.1.le
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hV.2
  obtain ⟨hα',hβ'⟩ := le_min_iff.mp h₁
  obtain ⟨hρ',h₄⟩ := le_min_iff.mp h₂
  obtain ⟨hε',h₅⟩ := le_min_iff.mp h₄
  obtain ⟨hs,hR'⟩ := le_min_iff.mp h₅
  obtain ⟨herr,h98⟩ := hcompat V ⟨hV.1,hα'⟩ hscale f e
  obtain ⟨hm,hp,hi⟩ := f.motion.run_integrable hg hh
    (fun l => (f.obs.vel l).aestronglyMeasurable)
    (fun l => (f.obs.field l).aestronglyMeasurable) f.continuous herr
  have htr (i : Fin 3) (ψ) (hψ : UnitTest 1 H ψ) :
      |∫ z in strip 1 H, trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R z i * ψ z| ≤
        B*V*√(meshWidth 0 k) :=
    (hpair V ⟨hV.1,hβ'⟩ f g hp i ψ hψ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right A T) hv)
        (sqrt_nonneg _))
  refine ⟨?_,fun i ψ hψ => (hunit (fun z =>
    trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R z i) _ (htr i) ψ hψ).1⟩
  obtain ⟨ht,_,htot⟩ := f.bounds hh hV.1 hT₀ (htrial V ⟨hV.1,hρ'⟩)
  have hsys := f.motion.finalSystem hg hh htot g.stationary
  have hsign := f.motion.trialSigns (htot.trans (by linarith only [hs])) g.signs
  have hz := hsmall V ⟨hv,hε'⟩ hsys
  let M := 1 + ‖stateMatrix γ (reference γ)‖
  have hZ (t) (ht : t ∈ Icc 0 H) (x) : ‖trialZ γ F.U t x‖ ≤ M :=
    (norm_le_norm_sub_add _ (stateMatrix γ (reference γ))).trans
      (add_le_add_left (hz t ht x) _)
  obtain ⟨ha',hd',hk'⟩ := ht.smooth_labels hh h₀ hT₀.le f.plan
  have hmix := MeshGenerators.local_mix hg hc f.motion f.generators ha' hd' hk'
  have hvar := hmix.variation
    (fun t ht i => (bandsQ_spec F.a F.d F.k ht i).2.2)
    (fun t ht i => (bandsQ_spec F.a F.d F.k ht i).2.1)
  have hR'' := (le_div_iff₀ (by positivity : 0 < 4*R)).mp hR'
  obtain ⟨_,hl⟩ := hsys.time_lipschitz hv (by linarith only [hs]) hR
    (by linarith only [hR'']) (fun D h => (hlabel D h).1) (by unfold M; positivity : 0 ≤ M)
    hZ hvar
  refine transport_of_split hB.le hv le_rfl hm hsys hsign
    (Eventually.of_forall fun x => ((hl x).mono (uIcc_of_le hh).subset).absolutelyContinuousOnInterval)
    hi herr hp ?_ ?_
  · exact h98.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left A T) hv) (by positivity))
  intro i ψ hψ
  exact (htr i ψ hψ).trans (mul_le_mul_of_nonneg_left
    (by linarith only [sq_nonneg (meshWidth 0 k)]) (mul_nonneg hB.le hv))

/-- Weak equation and entropy error for all tests, with the same finite
family as the signed estimate. In particular neither integrability nor
a weak residual estimate is a hypothesis. -/
theorem estimates_of_grid {C : ℝ} (hT₀ : 0 < T₀) (hW₀ : 0 < W₀) (hD₀ : 0 < D₀)
    (hg : 1 < γ) (hh : 0 < H) (hc : IsCutProfile H₀)
    (hC : 0 < C) :
    ∃ δ A M K a : ℝ, 0 < δ ∧ 0 < A ∧ 0 < M ∧ 0 < K ∧ 0 < a ∧
      ∀ V ∈ Ioc (0:ℝ) δ, ∃ D : Test → ℝ,
      ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {N k n d : ℕ}
        {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
        {S : Finset κ} {y : ν → ℝ}
        {φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
        {b σ h c G : ℝ},
      σ*b^3 ≤ 1 → FiniteRun γ V T₀ F H₀ φ r S y →
      AssignedGrid γ F H₀ φ r y N z P W b σ C K a h c G →
      TransportGeometry γ F H₀ S V W₀ D₀ →
      (∀ t ∈ Icc 0 H, Near 1 (reference γ) (A*V) (F.U t)) ∧
      EntropyBudget γ 1 H (reference γ) (A*V^3) F.U ∧
      TrialEstimate γ H (M*V) (reverseError (meshWidth 0 k) N 0) D F.U := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ε,J,B,K,a,_,hε,_,hB,hK,ha,_,ht⟩ := transport_of_grid hT₀ hW₀ hD₀ hg hh.le hc hC
  obtain ⟨δ,A,M,hδ,hA,hM,hfin⟩ := reverse_finite hg hp hh J hB.le
  refine ⟨min ε δ,A,M,K,a,lt_min hε hδ,hA,hM,hK,ha,?_⟩
  intro V hV
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hV.2
  obtain ⟨_,D,hD⟩ := hfin V ⟨hV.1,h₂⟩
  refine ⟨D,?_⟩
  intro κ ν _ _ N k n d F r S y φ z P W b σ h c G hscale f e g
  exact hD (by unfold reverseError; positivity) (ht V ⟨hV.1,h₁⟩ hscale f e g).1


end Signed
end Glass.Reverse12.Weighted

#print axioms Glass.Reverse12.Weighted.Signed.rightward
#print axioms Glass.Reverse12.Weighted.Signed.principals
#print axioms Glass.Reverse12.Weighted.Signed.ordinary
#print axioms Glass.Reverse12.Weighted.Signed.strip_pairing
#print axioms Glass.Reverse12.Weighted.Signed.transport_of_grid
#print axioms Glass.Reverse12.Weighted.Signed.estimates_of_grid
