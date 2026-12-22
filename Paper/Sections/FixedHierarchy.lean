import Paper.Sections.MeshSchedule

/-! §§8.3,9.1–2. The two stationary lower bounds and projection budget. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {H₀ φ : ℝ → ℝ}

theorem fixed_hierarchy (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε c₁ G D A₀ K : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < G ∧ 0 < D ∧ 0 < A₀ ∧ 0 < K ∧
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
      ShareBound G c b F w ∧ Prescribed F W ∧
      meshLoss γ F H₀ r ≤ K * bandsMass F.a F.d F.k 0 * (generationMass c b n)^2 ∧
      ∀ j : Fin (n+1), ∀ u,
        w j.val u / (max 1 (4096*G)*generationMass c b j.val) ≤ F.a.m (tag j u) 0 ∧
        ∀ t ∈ Icc 0 H, 2*(meshWidth 0 N)^5 ≤ F.a.X (tag j u) t - F.d.X (i j u) t →
        (1:ℝ)/3 ≤ (∫ s in (0:ℝ)..t, ∫ x in meshCell 0 N u.val,
          F.a.φ (tag j u) (x-F.a.X (tag j u) s)*F.d.φ (i j u) (x-F.d.X (i j u) s)) ∧
        ∀ x, |x-meshCenter N u| ≤ meshWidth 0 N →
        D / √c * (w j.val u / meshWidth 0 N) ≤
          A₀ * (b/4^j.val)^3 * F.a.m (tag j u) 0 / meshWidth 0 N ∧
        A₀ * (b/4^j.val)^3 * F.a.m (tag j u) 0 / meshWidth 0 N ≤
          F.k.labelDensity t x (r u) := by
  obtain ⟨η,hη,hsep⟩ := principal_separation hg (by linarith : 0 ≤ H)
  obtain ⟨ε,c₁,G,D,A₀,K,hε,hc₁,hG,hD,hA₀,hK,hr⟩ := realized_hierarchy hg hH hc hφ
  refine ⟨min ε η,min c₁ 1,G,D,A₀,K,by positivity,by positivity,hG,hD,hA₀,hK,?_⟩
  intro b hb c hc' n
  obtain ⟨hε',hη'⟩ := le_min_iff.mp hb.2
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hc'.2
  filter_upwards [eventually_gt_atTop 0,hr b ⟨hb.1,hε'⟩ c ⟨hc'.1,h₁⟩ n] with N hN he
  intro κ ν _ _ L J tag F W z r i y O w S _ hv hm hi hw hs ht hu
  have ha := hu.allPass hc hN hm
  have hgap := hsep b ⟨hb.1,hη'⟩ c ⟨hc'.1,h₂⟩ hv ha hm.table hm.cover hm.unique ht
  exact he hv ha hi hw hs hm.table (hu.inside hc) hgap

end Glass
