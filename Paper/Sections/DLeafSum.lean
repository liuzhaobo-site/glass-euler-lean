import Paper.Sections.DLeafSumTube

/-! §9.3. A single integrable majorant, independent of the strip test,
for the sum of all principal right-family transport terms. -/
open MeasureTheory Set Real
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem d_leaf_sum {γ H : ℝ} (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {H₀ φ : ℝ → ℝ} {O S : Finset κ}
      {J : Finset (Fin L)} {y : ν → ℝ} {W : Weights N c b}
      {r : Fin (10*N) ≃ ν} {tag : CellTag (Fin L) N n} {u : Fin (n+1) → Fin (10*N) → κ},
      F.Valid γ (reference γ) c b →
      MeshSchedule J tag W F r u y O S φ → MeshGaps F H₀ S → MeshGenerators γ F H₀ S →
      PrincipalMotion γ F S → (∀ᵐ t ∂dx H, CenterFlow F t) →
      let w := meshWidth 0 N
      let V := bandsMass F.a F.d F.k 0
      ∃ E : ℝ → ℝ, IntegrableOn E (Icc 0 H) ∧
        (∫ t in (0:ℝ)..H, E t) ≤ C*(w*V + w*V^2) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ ψ : Test, UnitTest 1 H ψ →
          ‖∑ i ∈ S, ∫ x in Ioo (0:ℝ) 1, (F.d.labelDensity t x i * ψ (t,x)) •
            frozenTerm γ (trialZ γ F.U t x) (F.R t (ld i)) (F.v t (ld i))‖ ≤ E t := by
  obtain ⟨η,K,hη,hK,hcost⟩ := d_leaf_cost hg hH
  obtain ⟨δ,_,hδ,_,htrib⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨min 1 (min (η/11) (δ/11)),K*(2*H+32),by positivity,by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n F H₀ φ O S J y W r tag u hv hm he hgen hp hflow w V
  obtain ⟨hb₁,hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨hbη,hbδ⟩ := le_min_iff.mp hb'
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc.2).2
  norm_num at h₀
  have ht := left_mem_Icc.mpr hH
  have hV : V ∈ Icc (0:ℝ) δ := ⟨add_nonneg
    (add_nonneg (F.a.nonneg_total ht) (F.d.nonneg_total ht)) (F.k.nonneg_total ht),
    h₀.trans (by linarith only [hbδ])⟩
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  have hbands := (htrib V hV hv.motion hd hv.eq le_rfl).2.1.bands
  obtain ⟨E,hi,hu,ha⟩ := d_leaf_sum_majorant F.a F.d F.k S hH hV.1 hm.mesh.small
    hm.mesh.kernel (fun i => (hm.mesh.right i).2) hbands
  refine ⟨fun t => K*E t,hi.const_mul _,?_,?_⟩
  · rw [intervalIntegral.integral_const_mul,mul_assoc K]
    exact mul_le_mul_of_nonneg_left hu hK.le
  have h := hcost hv (h₀.trans (by linarith only [hbη])) hm he hgen hp hflow
  unfold dx at h
  rw [restrict_Ioo_eq_restrict_Icc (b := H)] at h
  filter_upwards [ha,h] with t ht hs
  intro ψ hψ
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht hK.le))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => hs i hi ψ hψ

end Glass
