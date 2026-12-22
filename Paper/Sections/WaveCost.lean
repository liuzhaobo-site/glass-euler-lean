import Paper.Sections.WaveParameters

/-! §9.3. Principal a waves with the actual blended generators, moving
edges and the full correction of the speed in (8.1). -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

set_option maxHeartbeats 1300000 in
theorem wave_cost (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {H₀ φ : ℝ → ℝ} {S : Finset κ},
      F.Valid γ (reference γ) c b → IsCutProfile H₀ → IsLeafKernel φ →
      (∀ i, F.a.φ i = leafShape φ ((meshWidth 0 N)^5)) →
      meshWidth 0 N ∈ Ioc (0:ℝ) (1/16) → SharedSpeed F.a H₀ (meshWidth 0 N) →
      MeshGaps F H₀ S → WaveMotion γ F H₀ →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ ψ : Test, UnitTest 1 H ψ → ∀ l,
      let w := meshWidth 0 N
      let E := sweptCost F.a F.d w t + sweptCost F.a F.k w t
      let m := waveMass F.a H₀ w t l
      ‖∑ i : waveGroup F.a H₀ w t l, ∫ x in Ioo (0:ℝ) 1, waveFlux γ F t ψ i x‖ ≤
        C*(w*m + m*E + ∑ i : waveGroup F.a H₀ w t l, F.a.m i t *
          (‖F.R t (la i) - shockField γ (-1) m‖ + 4*E)) := by
  obtain ⟨K,hK,hL⟩ := label_bounds hg
  let B := max K 6
  have hB : 0 < B := hK.trans_le (le_max_left _ _)
  let P := stateMatrix γ (reference γ)
  obtain ⟨δ,C,hδ,hC,hf⟩ := principal_cost (P := P) hg (exp_pos _).ne' (exp_pos _).ne' hB
  obtain ⟨η,hη,hz⟩ := trial_matrix_small hg hH (reference γ) hδ
  obtain ⟨α,J,hα,_,hsys⟩ := run_system hg hH
  refine ⟨min (min α (1/44)) (min (δ/22) (η/11)),C,by positivity,hC,?_⟩
  intro b hb c hc' κ ν _ _ L N n F H₀ φ S hv hc hφ hshape hw hs hgap hm hsign
  obtain ⟨hu,hd⟩ := le_min_iff.mp hb.2
  obtain ⟨ha,hb'⟩ := le_min_iff.mp hu
  obtain ⟨hd',he⟩ := le_min_iff.mp hd
  have sys := (hsys b ⟨hb.1,ha⟩ c hc' hv hsign).1
  have hpos := hb.1
  have hV : 2*(11*b) ≤ 1/2 := by linarith only [hb']
  have hnear := hz (11*b) ⟨by positivity,by linarith only [he]⟩ sys
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    wave_speed_difference hg hv hc hw hs sys hV hm] with t ht hspeed
  intro ψ hψ l w E m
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
  rw [wave_flux_interval hg hv hc hw ht hs hφ hshape l hψ]
  refine h₁.trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hτ' hmass.1)) ?_) hC.le)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hleaf i]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((hspeed l).2 i)) (F.a.pos i t ht)

end Glass
