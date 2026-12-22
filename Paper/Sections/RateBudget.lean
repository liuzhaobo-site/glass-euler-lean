import Paper.Sections.RateMeasure
import Paper.Sections.FixedHierarchy

/-! §§8.3,9.1–2. Contribution of the projection to (9.5). -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {H₀ φ : ℝ → ℝ}

theorem rate_budget (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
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
      IntegrableOn (Function.uncurry (rateError γ F H₀ S)) (strip 1 H) ∧
      (∫ z in strip 1 H, ‖rateError γ F H₀ S z.1 z.2‖) ≤
        K * bandsMass F.a F.d F.k 0 * (generationMass c b n)^2 := by
  obtain ⟨η,hη,hi⟩ := projection_integral hg (by linarith : 0 ≤ H) hc
  obtain ⟨ε,c₁,_,_,_,K,hε,hc₁,_,_,_,hK,hr⟩ := fixed_hierarchy hg hH hc hφ
  refine ⟨min ε η,min c₁ 1,K,by positivity,by positivity,hK,?_⟩
  intro b hb c hc' n
  obtain ⟨hε',hη'⟩ := le_min_iff.mp hb.2
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hc'.2
  filter_upwards [eventually_gt_atTop 0,hr b ⟨hb.1,hε'⟩ c ⟨hc'.1,h₁⟩ n] with N hN he
  intro κ ν _ _ L J tag F W z r i y O w S _ hv hm hseed hw hs ht hu hz ho hvel
  have hproj := hi b ⟨hb.1,hη'⟩ c ⟨hc'.1,h₂⟩ hv ho
    (fun t h => ⟨fun l => le_trans (by norm_num) ((hvel t h).1 l).1,(hvel t h).2⟩)
    hφ hm.mesh.small (fun l => (hm.mesh.left l).2) hs r
  obtain ⟨hint,hbnd⟩ := hu.rate_integral hN hg hc ho hv.rows hproj
  exact ⟨hint,hbnd.trans (he hv hm hseed hw hs ht hu hz ho hvel).2.2.1⟩

end Glass
