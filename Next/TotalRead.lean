import Next.TotalFamily

noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical NNReal Topology
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {H₀ φ : ℝ → ℝ} {N n : ℕ}

variable {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

def TotalModel (γ H c b : ℝ) (H₀ : ℝ → ℝ) (hφ : IsLeafKernel φ) (n N : ℕ)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) : Prop :=
  ∃ (A : Fields H c b N n) (M B R : Order H N n → ℝ),
    TotalFields γ H₀ hw A M B R ∧
    ∀ (hH : 0 ≤ H) u D (h : FieldSolution γ H₀ hw A (fun σ => M σ + 1) D (fun σ => R σ + 1) u),
      InsideTotal γ M B R u → SlabReadout hH hφ h

theorem TotalModel.realize {hφ : IsLeafKernel φ}
    (h : TotalModel γ H c b H₀ hφ n N hw)
    (hg : 1 < γ) (hH : 0 ≤ H) (hb : 0 < b) (hc : IsCutProfile H₀)
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (hsmall : H * √(meshWidth 0 N) ≤ 1/2) : Ready γ H c b H₀ φ n N hw := by
  obtain ⟨A,M,B,R,hl,hd⟩ := h
  obtain ⟨u,D,hu,hi⟩ := hl.solve hc hH hb hr
  obtain ⟨hs,P,U,hU,hp,ht⟩ := (hd hH u D hu hi).readout hg hc
  let F : SortedFamily H c b N n (TrialLabels H N n) :=
    fun σ => (hu.solve σ).read hφ (hs σ) (P σ) (U σ)
  have hv (σ) := (hu.solve σ).read_laws hg hH hb.le hc hφ
    (hu.cont σ) (hl σ).1 (hs σ) (P σ) (U σ) (hU σ) (hp σ)
  have hx (σ p) : ReadsState (F σ p) (u σ p) :=
    assembled_state γ H₀ ((hu.solve σ).lip p).choose_spec
      ((hu.solve σ).acoustic (hs σ p)) hφ hw.1 (P σ p) (U σ p)
  refine ⟨F,fun σ => (hv σ).1,fun σ => (hv σ).2,?_⟩
  intro σ ρ x i j τ υ
  exact (hu.solve σ).same_data (hu.solve ρ) hc hH hb.le hsmall
    ((hv σ).1 ⟨x,i⟩).raw ((hv ρ).1 ⟨x,j⟩).raw (hx σ ⟨x,i⟩) (hx ρ ⟨x,j⟩)
    (hp σ ⟨x,i⟩).rates (hp ρ ⟨x,j⟩).rates (ht σ ρ x i j).1 (ht σ ρ x i j).2

end Glass.LeafTable
