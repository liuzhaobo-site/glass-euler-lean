import Paper.Sections.PositiveEntries
import Paper.Sections.HierarchyEstimate

/-! §9. Substitution into the mesh hierarchy, with the precision chosen
after b, c and n, uniformly in the actual runs. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped Classical Topology
namespace Glass

variable {γ H : ℝ} {H₀ φ : ℝ → ℝ}

theorem quadratic_cost (hg : 1 < γ) (hH : 512 ≤ H)
    (hp : IsCutProfile H₀) (hφ : IsLeafKernel φ) :
    ∃ ε G : ℝ, 0 < ε ∧ 0 < G ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1, ∀ n : ℕ,
    ∀ᶠ N : ℕ in atTop,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {w : ℕ → Fin (10*N) → ℝ}
      {S : Finset κ} [Nonempty (↥S)],
      F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → F.update J c b = z → RealCosts F H₀ φ i w →
      SharedSpeed F.a H₀ (meshWidth 0 N) → PrincipalTable F i S →
      InsideRows γ F tag i H₀ →
      (∀ t ∈ Icc 0 H, ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
        (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t) →
      ShareBound G c b F w := by
  obtain ⟨η,A,hη,hA,hentry⟩ := positive_entries hg (by linarith : 0 ≤ H) hp hφ
  obtain ⟨ε,G,hε,hG,hr⟩ := share_of_entry hg hH hp hφ A hA
  refine ⟨min ε η,G,by positivity,hG,?_⟩
  intro b hb c hc n
  obtain ⟨hε',hη'⟩ := le_min_iff.mp hb.2
  filter_upwards [eventually_gt_atTop 0,hentry b ⟨hb.1,hη'⟩ c hc n] with N hN he
  intro κ ν _ _ L J tag F W z r i y O w S _ hv ha hi hz hw hs ht hu hsep
  exact hr b ⟨hb.1,hε'⟩ c hc hN hv ha hi hw hs ht (he hv ha hi hz hw hs ht hu hsep)

theorem realized_hierarchy (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε c₁ G D A₀ K : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < G ∧ 0 < D ∧ 0 < A₀ ∧ 0 < K ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁, ∀ n : ℕ,
    ∀ᶠ N : ℕ in atTop,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {w : ℕ → Fin (10*N) → ℝ}
      {S : Finset κ} [Nonempty (↥S)],
      F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → RealCosts F H₀ φ i w → SharedSpeed F.a H₀ (meshWidth 0 N) →
      PrincipalTable F i S →
      InsideRows γ F tag i H₀ →
      (∀ t ∈ Icc 0 H, ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
        (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t) →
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
  obtain ⟨η,A,hη,hA,hentry⟩ := positive_entries hg (by linarith : 0 ≤ H) hc hφ
  obtain ⟨ε,c₁,G,D,A₀,K,hε,hc₁,hG,hD,hA₀,hK,hr⟩ := hierarchy_estimate hg hH hc hφ A hA
  refine ⟨min ε η,min c₁ 1,G,D,A₀,K,by positivity,by positivity,hG,hD,hA₀,hK,?_⟩
  intro b hb c hc' n
  obtain ⟨hε',hη'⟩ := le_min_iff.mp hb.2
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hc'.2
  filter_upwards [eventually_gt_atTop 0,hentry b ⟨hb.1,hη'⟩ c ⟨hc'.1,h₂⟩ n] with N hN he
  intro κ ν _ _ L J tag F W z r i y O w S _ hv ha hi hw hs ht hu hsep hz
  exact hr b ⟨hb.1,hε'⟩ c ⟨hc'.1,h₁⟩ hN hv ha hi hw hs ht (he hv ha hi hz hw hs ht hu hsep) hz

end Glass
