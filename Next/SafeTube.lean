import Next.ChartRange
import Next.TiltPush

noncomputable section
open Set Filter
open scoped Topology
namespace Glass.Tilt

def safeAt (γ d r a : ℝ) (S : ℝ → ℝ) (A : Set State)
    (z : Bool → Plane → ℝ) (p : Plane) :=
  diagonalAt (gasVelocity γ a S) z p ∧
    ∀ i, restartSafe γ d r S A i (pointArgs z i p)

variable {γ b d r a M : ℝ} {S : ℝ → ℝ} {A : Set State}
  {z : Bool → Plane → ℝ} {e : OpenPartialHomeomorph State State}

theorem safe_tube (hg : 1 < γ) (hs : ContDiff ℝ 2 S) (ha : IsOpen A)
    (hk : r < d) (hslope : a = r ∨ a = d)
    (K : Bool → Set Args) (hK : ∀ i, IsCompact (K i))
    (hp : ∀ i p, p ∈ K i → restartSafe γ d r S A i p) (hm : 1 ≤ M) :
    ∃ h : ℝ, 0 < h ∧ ∀ w : Bool → ℝ → ℝ,
      (∀ i, ContDiff ℝ 1 (w i)) → (∀ i, UniformContinuous (fderiv ℝ (w i))) →
      (∃ B : ℝ, ∀ i x, |w i x| ≤ B) → (∀ i x, ‖fderiv ℝ (w i) x‖ ≤ M-1) →
      ∃ z : Bool → Plane → ℝ, (∀ i x, z i (0,x) = w i x) ∧
        ∀ p : Plane, |p.1| < h →
          (∀ i, (p.2,w i p.2,w (!i) p.2) ∈ K i) → safeAt γ d r a S A z p := by
  have hf : ∀ i x, restartSafe γ d r S A i x →
      ContDiffAt ℝ 1 (gasVelocity γ a S i) x := by
    intro i x hx
    apply gasVelocity_reg hg hs
    rcases hslope with rfl|rfl
    · exact hx.1
    · exact hx.valid hk
  obtain ⟨h,_,hh,_,H⟩ := tube_diagonal K (restartSafe γ d r S A) hK
    (fun i x hx => (hp i x hx).near hg hs ha) hf hm
  refine ⟨h,hh,?_⟩
  intro w hw hu hb hd
  obtain ⟨z,hz,he⟩ := H w hw hu hb hd
  refine ⟨z,hz,?_⟩
  intro p ht hm'
  exact ((he p (abs_lt.mp ht)).2.2 hm').symm

theorem safe_push (hg : 1 < γ) (hs : ContDiff ℝ 2 S)
    (he : ∀ x, e x = gammaFlux γ b x)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    {B : ℝ} {w : Plane} (hk : r < d) (ha : a = r ∨ a = d)
    (h : safeAt γ d r a S e.source z (localTilt a B (unshift (1/chi γ b) w))) :
    TiltedAt γ e.symm
      (fun p => e (decode γ S (pointArgs z true (localTilt a B (unshift (1/chi γ b) p))))) w := by
  let p := unshift (1/chi γ b) w
  have hv : ∀ i, validArgs γ a S i (pointArgs z i (localTilt a B p)) := by
    intro i
    rcases ha with rfl|rfl
    · exact (h.2 i).1
    · exact (h.2 i).valid hk
  have hS : ContDiffAt ℝ 1 S p.2 := hs.contDiffAt.of_le (by norm_num)
  obtain ⟨hq,hv',hE⟩ := gas_reconstruction (p := p) hg hS hv h.1
  have hu := hE.solves (p := p) hg hq hv' hS
  have hu' := push_tilted (p := (p.2,p.1)) (U := fun x => gasState γ (localQ γ a B S z x)
    (localV a B z x) (S x.2)) hg he hr ((h.2 true).2.2 rfl) hu
  change TiltedAt γ e.symm _ (shift (1/chi γ b) p) at hu'
  rw [show shift (1/chi γ b) p = w from shift_unshift _ _] at hu'
  exact hu'

end Glass.Tilt

