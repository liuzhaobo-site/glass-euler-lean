import Next.BranchTotal
import Next.SlabRead

/-! §§8.4–9.3. A posteriori control of signed balances on compact charts. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped Matrix.Norms.Operator Classical NNReal Topology
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {H₀ φ : ℝ → ℝ} {N n : ℕ}

def TotalFields (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (A : Fields H c b N n) (M B R : Order H N n → ℝ) : Prop :=
  ∀ σ, BeforeLaunch H₀ hw (A σ) ∧
    ∃ K, MassBounds γ H₀ hw (A σ) K (M σ) (B σ) (R σ)

variable {A : Fields H c b N n} {M B R : Order H N n → ℝ}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

def InsideTotal (γ : ℝ) (M B R : Order H N n → ℝ) (u : States H c b N n) : Prop :=
  ∀ σ p t, t ∈ Icc 0 H → u σ p t ∈ interior (massRegion γ (M σ) (B σ) (R σ) H N n)

theorem TotalFields.solve (h : TotalFields γ H₀ hw A M B R)
    (hc : IsCutProfile H₀) (hH : 0 ≤ H) (hb : 0 < b)
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n))) :
    ∃ u D, FieldSolution γ H₀ hw A (fun σ => M σ + 1) D (fun σ => R σ + 1) u ∧
      InsideTotal γ M B R u := by
  have aux (σ : Order H N n) : ∃ v, Solves γ H₀ hw (A σ) v ∧
      Continuous (Function.uncurry v) ∧
      ∀ p t, t ∈ Icc 0 H → v p t ∈ interior (massRegion γ (M σ) (B σ) (R σ) H N n) := by
    obtain ⟨K,hK⟩ := (h σ).2
    obtain ⟨u,hu,hi⟩ := hK.solve hc hH hb hr
    obtain ⟨v,hv,hv',he⟩ := hu.extend hH
    exact ⟨v,hv,hv',fun p t ht => (he p ht).symm ▸ hi p t ht⟩
  choose v hv hc' hi using aux
  have bound (σ : Order H N n) : ∃ D : ℝ, ∀ p t, t ∈ Icc 0 H → (v σ p t).2.1 ∈ ball 0 D := by
    let _ := compact_branch hH hb c σ
    obtain ⟨D,hD⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0:ℝ)) (b := H))).exists_bound_of_continuousOn
      (hc' σ).snd.fst.continuousOn
    refine ⟨D+1,fun p t ht => ?_⟩
    rw [mem_ball,dist_zero_right]
    exact lt_of_le_of_lt (hD (p,t) ⟨mem_univ _,ht⟩) (lt_add_one _)
  choose D hD using bound
  refine ⟨v,D,⟨hv,hc',?_⟩,hi⟩
  intro σ p t ht
  have hx := interior_subset (hi σ p t ht)
  exact mem_interior_stateBox
    (closedBall_subset_ball (lt_add_one _) hx.1) (hD σ p t ht)
    (closedBall_subset_ball (lt_add_one _) hx.2.2)

end Glass.LeafTable

