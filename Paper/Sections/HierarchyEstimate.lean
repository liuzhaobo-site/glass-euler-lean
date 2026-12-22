import Paper.Sections.EntryInequality
import Paper.Sections.MeshVolume
import Paper.Sections.MeshOutput

/-! §9. A single choice of constants for all generations, actual
slot inputs, stationary densities and the total projection loss. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {H₀ φ : ℝ → ℝ}

theorem hierarchy_estimate (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (A : ℝ) (hA : 0 < A) :
    ∃ ε c₁ G D A₀ K : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < G ∧ 0 < D ∧ 0 < A₀ ∧ 0 < K ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {w : ℕ → Fin (10*N) → ℝ}
      {S : Finset κ} [Nonempty (↥S)],
      0 < N → F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → RealCosts F H₀ φ i w → SharedSpeed F.a H₀ (meshWidth 0 N) →
      PrincipalTable F i S →
      EntryInequality A c b F H₀ S →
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
  have hp : reference γ 1 = 0 := rfl
  obtain ⟨ε,G,hε,hG,hw⟩ := share_of_entry hg hH hc hφ A hA
  obtain ⟨δ,D,A₀,hδ,hD,hA₀,hout⟩ := mesh_output hg hp hH G
  obtain ⟨β,c₁,K,hβ,hc₁,hle,hK,hloss⟩ := mesh_loss_volume hg hH hc G hG
  obtain ⟨η,c₂,hη,hc₂,_,hpres⟩ := first_prescribed hg hp hH
  refine ⟨min (min ε δ) (min β η),min c₁ c₂,G,D,A₀,K,by positivity,by positivity,
    hG,hD,hA₀,hK,?_⟩
  intro b hb c hc' κ ν _ _ L N n J tag F W z r i y O w S _ hN hv ha hi hr hs ht hf hz ho hvel
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb.2
  obtain ⟨hε',hδ'⟩ := le_min_iff.mp h₁
  obtain ⟨hβ',hη'⟩ := le_min_iff.mp h₂
  obtain ⟨hc₁',hc₂'⟩ := le_min_iff.mp hc'.2
  have h₃ : c ∈ Ioc (0:ℝ) 1 := ⟨hc'.1,hc₁'.trans hle⟩
  have hshare := hw b ⟨hb.1,hε'⟩ c h₃ hN hv ha hi hr hs ht hf
  refine ⟨hshare,hpres b ⟨hb.1,hη'⟩ c ⟨hc'.1,hc₂'⟩ hN hv ha.first hi hz,
    hloss b ⟨hb.1,hβ'⟩ c ⟨hc'.1,hc₁'⟩ hN hv ha hi hz hshare hr ho hs hvel,?_⟩
  intro j u
  refine ⟨hshare.target_mass_lower ha hi hz hc'.1 hb.1 j u,?_⟩
  intro t htt hpass
  exact ⟨ha.shape_overlap hH hi hz j u htt hpass,
    hout b ⟨hb.1,hδ'⟩ c h₃ hN hv ha hi hz hshare j u t htt hpass⟩

end Glass
