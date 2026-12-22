import Paper.Sections.AnchoredBudget
import Paper.Sections.RunIncrement
import Paper.Sections.GeneratorLocal
import Paper.Sections.BalanceSmooth

/-! §9.3. Compatibility estimate for a fixed point satisfying the mesh dynamics. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false


variable {γ H : ℝ} {H₀ φ : ℝ → ℝ}



theorem compatibility_budget (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε c₁ K : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < K ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁, ∀ n : ℕ,
    ∀ᶠ N : ℕ in atTop,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) ≃ ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {w : ℕ → Fin (10*N) → ℝ}
      {S : Finset κ} [Nonempty (↥S)],
      F.Valid γ (reference γ) c b → MeshSchedule J tag W F r i y O S φ →
      F.Seeded J z tag → RealCosts F H₀ φ i w → SharedSpeed F.a H₀ (meshWidth 0 N) →
      PrincipalMotion γ F S → MeshRows γ F H₀ r tag i S →
      F.update J c b = z → F.Observables γ →
      (∀ t ∈ Icc 0 H, (∀ l, F.v t (la l) ∈ Icc (1/2:ℝ) 3) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      MeshGenerators γ F H₀ S → MeshGaps F H₀ S → (∀ᵐ t ∂dx H, CenterFlow F t) →
      let E := compatError (trialZ γ F.U) (runPhi F)
      IntegrableOn (Function.uncurry E) (strip 1 H) ∧
      (∫ z in strip 1 H, ‖E z.1 z.2‖) ≤ K * bandsMass F.a F.d F.k 0 * trialError c b n N := by
  have hH' : 0 ≤ H := by linarith
  obtain ⟨α,hα,hmass⟩ := mass_evolution hg hH'
  obtain ⟨β,hβ,hd⟩ := run_matrix_ac hg hH'
  obtain ⟨δ,hδ,hmix⟩ := schedule_mixing hg hH' hc
  obtain ⟨η,hη,hsmooth⟩ := balance_smooth hg hH'
  obtain ⟨ε,c₁,C,hε,hc₁,hC,hr⟩ := anchored_budget hg hH hc hφ
  refine ⟨min (min α β) (min ε (min δ η)),min c₁ 1,C,by positivity,by positivity,hC,?_⟩
  intro b hb c hc' n
  obtain ⟨hab,hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨ha',hd'⟩ := le_min_iff.mp hab
  obtain ⟨he',h'⟩ := le_min_iff.mp hb'
  obtain ⟨hδ',hη'⟩ := le_min_iff.mp h'
  obtain ⟨hc₁',hc₂⟩ := le_min_iff.mp hc'.2
  have hw : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝 0) := by
    simpa [meshWidth] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have hlim : Tendsto (fun N : ℕ => H*√(meshWidth 0 N)) atTop (𝓝 0) := by
    simpa using hw.sqrt.const_mul H
  filter_upwards [hr b ⟨hb.1,he'⟩ c ⟨hc'.1,hc₁'⟩ n,eventually_gt_atTop 0,
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with N he hN hsmall
  intro κ ν _ _ L J tag F W z r i y O w S _ hv hm hseed hw hs ht hu hz ho hvel hgen hgaps hflow E
  have hsign := fun t h => And.intro
    (fun l => le_trans (by norm_num : (0:ℝ) ≤ 1/2) ((hvel t h).1 l).1) (hvel t h).2
  have hplan := hm.mesh.plan (F.fixed z hseed.initial hz).1
  obtain ⟨h₁,h₂,h₃⟩ := hsmooth b ⟨hb.1,hη'⟩ c ⟨hc'.1,hc₂⟩ hv hplan
  have hm' := MeshGenerators.local_mix hg hc hv.motion hgen h₁ h₂ h₃
  have hvar := hm'.variation
    (fun t ht i => (bandsQ_spec F.a F.d F.k ht i).2.2)
    (fun t ht i => (bandsQ_spec F.a F.d F.k ht i).2.1)
  obtain ⟨⟨J',hl⟩,_⟩ := hd b ⟨hb.1,hd'⟩ c ⟨hc'.1,hc₂⟩ hv hsign hvar
  have hf := hmass b ⟨hb.1,ha'⟩ c ⟨hc'.1,hc₂⟩ hv hseed.initial hz hplan
  have hbr := hmix b ⟨hb.1,hδ'⟩ c ⟨hc'.1,hc₂⟩ hN (le_of_lt hsmall)
    hv hm hu ht hs hgen hgaps
  exact he hv hm hseed hw hs ht hu hz ho hvel hm'
    (run_increment hg hH' hc hv.motion hplan hgen h₁ h₂ h₃ hl hf hflow hbr)

end Glass
