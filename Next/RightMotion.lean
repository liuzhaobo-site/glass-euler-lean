import Next.RightLaw

noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

theorem Solves.right_motion (h : Solves γ H₀ hw A u) (ha : RightLaw γ H₀ φ A)
    (hH : 0 ≤ H) (hφ : IsLeafKernel φ)
    (hs : ∀ p, StrictVelocities H N n (actualRate hw.1 (sampled H₀ hw A) p (u p)))
    (P : Branch c b σ → Allocation H N n) (p : Branch c b σ) :
    let F := h.read hφ hs P (fun z => extendedPath hH (gasPath γ H₀ φ (u z))) p
    PrincipalMotion γ F (principalSet H N n) ∧
    ∀ i ∉ principalSet H N n, ∀ᵐ t ∂volume.restrict
      (Icc ((TrialLabels.table H N n).time i) H),
        F.v t (ld i) = -acousticC γ (log (pressure γ (F.U t (F.d.X i t))))
          (entropy γ (F.U t (F.d.X i t))) := by
  intro F
  have he {t : ℝ} (ht : t ∈ Icc 0 H) : F.U t = gasPath γ H₀ φ (u p) t :=
    extendedPath_eq hH (gasPath γ H₀ φ (u p)) ht
  have hoo : ∀ᵐ t ∂volume.restrict (Icc 0 H), t ∈ Ioo (0:ℝ) H := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  constructor
  · intro i
    filter_upwards [hoo,h.derivatives p] with t ht hd
    dsimp only
    rw [he ⟨ht.1.le,ht.2.le⟩]
    have hy := dCenter_hasDerivAt i.val hd
    rw [h.right_rate ha p ⟨ht.1.le,ht.2⟩,rightVelocity_principal _ _ _ _ _ _ _ _ _ _ i.property] at hy
    exact hy
  intro i hi
  have hsub : Icc ((TrialLabels.table H N n).time i) H ⊆ Icc (0:ℝ) H :=
    Icc_subset_Icc_left ((TrialLabels.table H N n).time_mem hw.1 hi).1
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset hsub hoo,
    ae_restrict_of_ae_restrict_of_subset hsub (h.derivatives p),
    ae_restrict_of_ae_restrict_of_subset hsub (bandSpeed_deriv F.a F.d F.k (ld i))]
      with t htime ht hd hv
  have hy := dCenter_hasDerivAt i hd
  have hy' : F.v t (ld i) = (actualRate hw.1 (sampled H₀ hw A) p (u p) t).1.2 i :=
    hv.unique hy
  rw [hy',he ⟨ht.1.le,ht.2.le⟩,h.right_rate ha p ⟨ht.1.le,ht.2⟩,
    rightVelocity_ordinary _ _ _ _ _ _ _ _ hi htime.1]
  rfl

end Glass.LeafTable

