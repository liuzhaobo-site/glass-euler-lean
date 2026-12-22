import Paper.Sections.WaveBudget
import Paper.Sections.DLeafSum
import Paper.Sections.OrdinaryCost
import Paper.Sections.TransportSum

/-! §9.3. Integrated cost of all three families at an actual mesh
fixed point. The mass factor is retained even at zero strength. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

theorem transport_arithmetic {A D O w V : ℝ} (hA : 0 < A) (hD : 0 < D) (hO : 0 < O)
    (hw : w ∈ Ioc (0:ℝ) (1/16)) (hv : V ∈ Icc (0:ℝ) 1) :
    A*(w*V+w*V^2+√w*V^3) + D*(w*V+w*V^2) + O*(w*V^2+√w*V^3) ≤
      (3*A+2*D+2*O)*V*√w := by
  have hs : w ≤ √w := Real.le_sqrt_of_sq_le (by nlinarith [hw.1,hw.2])
  have h₂ : V^2 ≤ V := by nlinarith [hv.1,hv.2]
  have h₃ : V^3 ≤ V := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (sq_nonneg _) hv.2).trans h₂
  have he := mul_le_mul_of_nonneg_right hs hv.1
  have hl := mul_le_mul hs h₂ (sq_nonneg V) (sqrt_nonneg w)
  have hr := mul_le_mul_of_nonneg_left h₃ (sqrt_nonneg w)
  linarith only [mul_le_mul_of_nonneg_left he hA.le,mul_le_mul_of_nonneg_left hl hA.le,
    mul_le_mul_of_nonneg_left hr hA.le,mul_le_mul_of_nonneg_left he hD.le,
    mul_le_mul_of_nonneg_left hl hD.le,mul_le_mul_of_nonneg_left hl hO.le,
    mul_le_mul_of_nonneg_left hr hO.le]

theorem transport_budget (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {φ : ℝ → ℝ} {O S : Finset κ}
      {J : Finset (Fin L)} {y : ν → ℝ} {W : Weights N c b}
      {r : Fin (10*N) ≃ ν} {tag : CellTag (Fin L) N n} {u : Fin (n+1) → Fin (10*N) → κ}
      {z : Slot J (n+1) (Fin (10*N))},
      F.Valid γ (reference γ) c b → MeshSchedule J tag W F r u y O S φ →
      F.Seeded J z tag → F.update J c b = z → F.Observables γ →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      SharedSpeed F.a H₀ (meshWidth 0 N) → MeshGaps F H₀ S → MeshGenerators γ F H₀ S →
      PrincipalMotion γ F S → (∀ᵐ t ∂dx H, CenterFlow F t) →
      WaveMotion γ F H₀ → LaunchSteps F S → OrdinarySpeed γ F S →
      ∀ i : Fin 3, ∀ ψ : Test, UnitTest 1 H ψ →
        |∫ z in strip 1 H, trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R z i * ψ z| ≤
          K * bandsMass F.a F.d F.k 0 * √(meshWidth 0 N) := by
  obtain ⟨α,A,hα,hA,ha⟩ := wave_budget hg hH hc
  obtain ⟨δ,D,hδ,hD,hd⟩ := d_leaf_sum hg hH
  obtain ⟨η,Q,hη,hQ,ho⟩ := ordinary_cost hg hH
  obtain ⟨β,hβ,ht⟩ := transport_sum hg hH
  refine ⟨min (min α δ) (min η (min β (1/11))),3*A+2*D+2*Q,by positivity,by positivity,?_⟩
  intro b hb c hc' κ ν _ _ L N n F φ O S J y W r tag u z hv hm hseed hfix hobs hsign
    hs hgap hgen hp hflow hw hl he i ψ hψ
  obtain ⟨had,hob⟩ := le_min_iff.mp hb.2
  obtain ⟨ha',hd'⟩ := le_min_iff.mp had
  obtain ⟨ho',hb'⟩ := le_min_iff.mp hob
  obtain ⟨ht',hh⟩ := le_min_iff.mp hb'
  have hplan := hm.mesh.plan (F.fixed z hseed.initial hfix).1
  obtain ⟨Ea,ia,ba,ta⟩ := ha b ⟨hb.1,ha'⟩ c hc' hv hplan.kernel
    (fun i => (hplan.left i).2) hplan.small hs hgap hw hgen hsign
  obtain ⟨Ed,id',bd,td⟩ := hd b ⟨hb.1,hd'⟩ c hc' hv hm hgap hgen hp hflow
  obtain ⟨Eo,io,bo,to'⟩ := ho b ⟨hb.1,ho'⟩ c hc' hv hgen hsign hplan hgap hobs hl he
  have h := ht b ⟨hb.1,ht'⟩ c hc' hv hobs S (fun t => Ea t + Ed t + Eo t)
    ((ia.add id').add io) (by
      filter_upwards [ta,td,to'] with t hat hdt hot
      intro χ hχ
      exact add_le_add (add_le_add (hat χ hχ) (hdt χ hχ)) (hot χ hχ)) i ψ hψ
  refine h.trans ?_
  have hI {f : ℝ → ℝ} (hi : IntegrableOn f (Icc 0 H)) :
      IntervalIntegrable f volume 0 H := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hH]
    exact hi
  rw [intervalIntegral.integral_add ((hI ia).add (hI id')) (hI io),
    intervalIntegral.integral_add (hI ia) (hI id')]
  have h₀ := hv.init.bounds ⟨hb.1.le,by linarith only [hh]⟩ hc'.2
  norm_num at h₀
  refine (add_le_add (add_le_add ba bd) bo).trans
    (transport_arithmetic hA hD hQ hplan.small ⟨?_,h₀.2.trans (by linarith only [hh])⟩)
  have ht₀ := left_mem_Icc.mpr hH
  exact add_nonneg (add_nonneg (F.a.nonneg_total ht₀) (F.d.nonneg_total ht₀))
    (F.k.nonneg_total ht₀)

end Glass
