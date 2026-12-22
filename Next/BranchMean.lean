import Next.BranchMass
import Next.StateSwap
import Paper.Sections.BandedVelocity

/-! §§7–8. Recover the matrix equation from the final block of the ODE. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

variable {p : Branch c b σ}

theorem Solves.mean_equation (h : Solves γ H₀ hw A u) (hH : 0 ≤ H)
    (F : FieldRun H N n)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 H),
      (actualRate hw.1 (sampled H₀ hw A) p (u p) t).2.2 =
      -(∫ x in (0:ℝ)..1, stateMatrix γ (F.U t x) *
        spatialPhi γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t x)) :
    SpatialMean γ (reference γ) F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n)
      (fun t => (u p t).2.2) F.U := by
  refine ⟨?_,?_,?_⟩
  · change (u p 0).2.2 = _
    rw [h.initial]
    rfl
  · let proj : EState H N n →L[ℝ] GasMatrix :=
      (ContinuousLinearMap.snd ℝ _ GasMatrix).comp (ContinuousLinearMap.snd ℝ _ _)
    exact proj.lipschitzWith.comp_absolutelyContinuousOnInterval (h.ac hH p)
  · filter_upwards [h.derivatives p,hr] with t hd he
    exact (mean_hasDerivAt hd).deriv.trans he

theorem Solves.book (h : Solves γ H₀ hw A u) (hH : 0 ≤ H)
    (hc : IsCutProfile H₀) (F : FieldRun H N n) {D : ℝ}
    (hrec : ∀ t ∈ Icc 0 H, Reconstructed γ
      (spatialR γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t)
      (u p t).2.2 D (F.U t))
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 H),
      (actualRate hw.1 (sampled H₀ hw A) p (u p) t).2.2 =
      -(∫ x in (0:ℝ)..1, stateMatrix γ (F.U t x) *
        spatialPhi γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t x)) :
    BookMotion F.a F.d F.k γ (reference γ) F.U (fun t => (u p t).2.2)
      (bandSpeed F.a F.d F.k)
      (spatialMass F.a F.d H₀ (meshWidth 0 N) (principalSet H N n))
      (spatialField γ F.a F.d H₀ (meshWidth 0 N) (principalSet H N n)) :=
  SpatialMean.banded F.a F.d F.k (h.mean_equation hH F hr) hc hrec

end Glass.LeafTable
