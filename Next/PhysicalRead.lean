import Next.GasContinuous
import Next.MeanRemoval
import Next.SlabRead

/-! §§7.2–8.4. Recover the true mean from the flux identity, then read
the physical profile with the same bound as the projected reconstruction. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b M B r δ C : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

def gasPath (γ : ℝ) (H₀ φ : ℝ → ℝ) (v : ℝ → EState H N n) : Path :=
  fun t => sliceProfile γ H₀ φ (meshWidth 0 N) (v 0).1.1 (meshCenter N)
    (principalSet H N n) t (v t)

theorem Solves.gas_profile (h : Solves γ H₀ hw A u)
    (hr : SliceRange γ (reference γ) r δ C) (hH : 0 ≤ H)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hB : B ≤ δ)
    (hs : ∀ p, StrictVelocities H N n (actualRate hw.1 (sampled H₀ hw A) p (u p)))
    (P : Branch c b σ → Allocation H N n) (p : Branch c b σ)
    (hm : ∀ t ∈ Icc 0 H, u p t ∈ massRegion γ M B r H N n) :
    let F := h.read hφ hs P (fun z => extendedPath hH (gasPath γ H₀ φ (u z))) p
    (∀ᵐ t ∂volume.restrict (Icc 0 H),
      (actualRate hw.1 (sampled H₀ hw A) p (u p) t).2.2 =
      -(∫ x in (0:ℝ)..1, stateMatrix γ (F.U t x) *
        spatialPhi γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t x)) →
    ∀ t ∈ Icc 0 H, Reconstructed γ
      (spatialR γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t)
      (u p t).2.2 (C * B) (F.U t) := by
  intro F hflux
  have hmean := h.mean_equation (p := p) hH F hflux
  refine hmean.unproject (D := C * B) ?_
  intro t ht
  have hv := hm t ht
  have hrec := (hr.estimates hc hφ hw.1 (u p 0).1.1 (meshCenter N)
    (principalSet H N n) t (u p t) B hv.2.1 hB hv.2.2).2.2.2
  have hR : sliceR γ H₀ φ (meshWidth 0 N) (u p 0).1.1 (meshCenter N)
      (principalSet H N n) t (u p t) =
      spatialR γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t :=
    assembled_sliceR (γ := γ) (H₀ := H₀) (h.lip p).choose_spec (h.acoustic (hs p))
      hφ hw.1 (P p) (extendedPath hH (gasPath γ H₀ φ (u p))) t
  have hu : F.U t = gasPath γ H₀ φ (u p) t :=
    extendedPath_eq hH (gasPath γ H₀ φ (u p)) ht
  rw [← hR,hu]
  exact hrec

end Glass.LeafTable
