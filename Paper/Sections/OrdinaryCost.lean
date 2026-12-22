import Paper.Sections.OrdinarySum
import Paper.Sections.OrdinaryFreeze
import Paper.Sections.UnitTest

/-! §9.3. The ordinary d contribution to the transport residual. The
same integrable error function controls every test on a common set of
times. Ordinary centres need not lie in the physical interval. -/
noncomputable section
open MeasureTheory Filter Set Real Function
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

def OrdinarySpeed (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (S : Finset κ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ i ∈ Sᶜ, 0 < F.d.m i t →
    F.v t (ld i) = -acousticC γ (log (pressure γ (F.U t (F.d.X i t))))
      (entropy γ (F.U t (F.d.X i t)))

/-- Freeze only positive-mass ordinary labels. Dormant labels need no
centre-speed identity because their densities vanish on the whole line. -/
theorem ordinary_cost_slice (hg : 1 < γ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {H₀ : ℝ → ℝ} {S : Finset κ} {V D : ℝ},
      TrialSystem γ H V D (reference γ) F.U F.A (bandsQ F.a F.d F.k) F.v F.R →
      MeshGenerators γ F H₀ S → OrdinarySpeed γ F S →
      (∀ t ∈ Icc 0 H, ∀ x, ‖trialZ γ F.U t x - stateMatrix γ (reference γ)‖ ≤ r) →
      ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ ψ : Test, UnitTest 1 H ψ →
        ‖∫ x in Ioo (0:ℝ) 1, ∑ i ∈ Sᶜ, (F.d.labelDensity t x i * ψ (t,x)) •
          frozenTerm γ (trialZ γ F.U t x) (F.R t (ld i)) (F.v t (ld i))‖ ≤
          C * ordinarySum γ F S (Ioo 0 1) t := by
  obtain ⟨r,C,hr,hC,hf⟩ := trial_ordinary_freeze hg (reference γ)
  refine ⟨r,C,hr,hC,?_⟩
  intro κ ν _ _ L N n F H₀ S V D sys hgen hom hz
  filter_upwards [ae_restrict_mem measurableSet_Icc,hom] with t ht hspeed
  intro ψ hψ
  let e : κ ↪ Labels (Fin L) κ ν := ⟨ld, fun _ _ he => Sum.inr.inj (Sum.inl.inj he)⟩
  let Y : Labels (Fin L) κ ν → ℝ :=
    Sum.elim (Sum.elim (fun _ => 0) (fun i => F.d.X i t)) (fun _ => 0)
  let I := Sᶜ.filter (fun i => 0 < F.d.m i t)
  have hi (l) (hl : l ∈ I.map e) : F.R t l = gasGenerator γ (-1) 0 (-1) ∧
      F.v t l = -acousticC γ (log (pressure γ (F.U t (Y l)))) (entropy γ (F.U t (Y l))) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hi
    refine ⟨?_,hspeed i hi hm⟩
    change F.R t (ld i) = _
    rw [hgen.right t ht i,ite_eq_right (Finset.mem_compl.mp hi),shockField_zero hg]
  have hc : Continuous (fun x => ψ (t,x)) :=
    hψ.1.1.continuous.comp (continuous_const.prodMk continuous_id)
  have he := hf sys t ht (I.map e) Y (Ioo 0 1) (fun x => ψ (t,x)) hi
    hc.aestronglyMeasurable (fun x => hψ.2.1 (t,x)) (hz t ht)
  simp only [Finset.sum_map] at he
  have hsub : I ⊆ Sᶜ := Finset.filter_subset _ _
  have hzero (i) (hi : i ∈ Sᶜ) (hn : i ∉ I) (x : ℝ) : F.d.labelDensity t x i = 0 := by
    have hm : F.d.m i t = 0 := le_antisymm
      (not_lt.mp (fun hp => hn (Finset.mem_filter.mpr ⟨hi,hp⟩))) (F.d.pos i t ht)
    rw [TrialBand.labelDensity,hm,zero_mul]
  have hl (x : ℝ) :
      (∑ i ∈ I, (F.d.labelDensity t x i * ψ (t,x)) •
        frozenTerm γ (trialZ γ F.U t x) (F.R t (ld i)) (F.v t (ld i))) =
      ∑ i ∈ Sᶜ, (F.d.labelDensity t x i * ψ (t,x)) •
        frozenTerm γ (trialZ γ F.U t x) (F.R t (ld i)) (F.v t (ld i)) := by
    exact Finset.sum_subset hsub (fun i hi hn => by rw [hzero i hi hn,zero_mul,zero_smul])
  have hu : (∑ i ∈ I, ∫ x in Ioo (0:ℝ) 1, F.d.labelDensity t x i *
      ‖trialZ γ F.U t x - trialZ γ F.U t (F.d.X i t)‖) =
      ordinarySum γ F S (Ioo 0 1) t := by
    apply Finset.sum_subset hsub
    intro i hi hn
    simp only [hzero i hi hn,zero_mul,integral_zero]
  simp_rw [← hl,← hu]
  exact he

theorem ordinary_cost (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {H₀ φ : ℝ → ℝ} {S O : Finset κ}
      {J : Finset (Fin L)} {y : ν → ℝ},
      F.Valid γ (reference γ) c b → MeshGenerators γ F H₀ S →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      MeshPlan F.a F.d F.k F.P y J O φ (meshWidth 0 N) → MeshGaps F H₀ S →
      F.Observables γ → LaunchSteps F S → OrdinarySpeed γ F S →
      let w := meshWidth 0 N
      let V := bandsMass F.a F.d F.k 0
      ∃ E : ℝ → ℝ, IntegrableOn E (Icc 0 H) ∧
        (∫ t in (0:ℝ)..H, E t) ≤ C*(w*V^2 + √w*V^3) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ ψ : Test, UnitTest 1 H ψ →
          ‖∫ x in Ioo (0:ℝ) 1, ∑ i ∈ Sᶜ, (F.d.labelDensity t x i * ψ (t,x)) •
            frozenTerm γ (trialZ γ F.U t x) (F.R t (ld i)) (F.v t (ld i))‖ ≤ E t := by
  obtain ⟨r,C,hr,hC,hf⟩ := ordinary_cost_slice (H:=H) hg
  obtain ⟨δ,hδ,hz⟩ := trial_matrix_small hg hH (reference γ) hr
  obtain ⟨η,_,hη,_,hs⟩ := run_system hg hH
  obtain ⟨α,D,hα,hD,hl⟩ := launch_window hg hH
  obtain ⟨β,K,hβ,hK,hu⟩ := ordinary_tube hg hH hD.le
  refine ⟨min (min α β) (min η (δ/11)),C*K,by positivity,by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n F H₀ φ S O J y hv hgen hvel hp hgap ho hlaunch hom w V
  obtain ⟨hab,hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨ha,hbβ⟩ := le_min_iff.mp hab
  obtain ⟨hbη,hbδ⟩ := le_min_iff.mp hb'
  have hw := hl b ⟨hb.1,ha⟩ c hc hv hp hlaunch
  obtain ⟨hi,ht⟩ := hu b ⟨hb.1,hbβ⟩ c hc hv hvel hp hgap ho hw
  obtain ⟨he,he'⟩ := ordinary_sum_integral hH hv.motion hi (Ioo 0 1)
  have sys := (hs b ⟨hb.1,hbη⟩ c hc hv hvel).1
  have hsmall := hz (11*b) ⟨mul_nonneg (by norm_num) hb.1.le,by linarith only [hbδ]⟩ sys
  refine ⟨fun t => C * ordinarySum γ F S (Ioo 0 1) t,he.integrable.const_mul C,?_,
    hf sys hgen hom hsmall⟩
  rw [intervalIntegral.integral_const_mul,mul_assoc C K]
  exact mul_le_mul_of_nonneg_left (he'.trans ht) hC.le

end Glass
