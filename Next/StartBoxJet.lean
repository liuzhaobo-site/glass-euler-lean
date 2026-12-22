import Next.DecodeJet
import Next.InitialBox

open Set Filter
open scoped Topology
namespace Glass.Tilt

variable {γ b d r x h : ℝ} {S : ℝ → ℝ} {I : Set ℝ} {V : ℝ → State}
  {z : Bool → Plane → ℝ} {e : OpenPartialHomeomorph State State} {Y : Plane → State}

theorem decode_trace (hg : 1 < γ) {p : Plane} {y : State} (hy : y ∈ e.target)
    (hp : Physical γ (e.symm y)) (hs : entropy γ (e.symm y) = S p.2)
    (hz : ∀ i, z i p = chartInv γ e.symm i y) :
    e (decode γ S (pointArgs z true p)) = y := by
  have hu : pointArgs z true p = chartArgs γ e.symm true p.2 y := by
    simp only [pointArgs,chartArgs,hz]
  rw [hu,chart_decode hg hp hs,e.right_inv hy]

theorem startBox_jet (hg : 1 < γ) (hs : ContDiff ℝ 2 S)
    (he : ∀ x, e x = gammaFlux γ b x)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (hd : d = 1/chi γ b) (hk : r < d) (hh : 0 < h) (hx : I ∈ 𝓝 x)
    (hy : TiltedAt γ e.symm Y (0,x)) (hv : ∀ u, Y (0,u) = V u)
    (hw : ∀ p ∈ startBox I h, safeAt γ d r d S e.source z p)
    (hi : ∀ u ∈ I, e (decode γ S (pointArgs z true (0,u))) = V u) :
    ∀ i, z i (0,x) = chartInv γ e.symm i (Y (0,x)) ∧
      fderiv ℝ (z i) (0,x) = fderiv ℝ (chartInv γ e.symm i ∘ Y) (0,x) := by
  have hK : startBox I h ∈ 𝓝 ((0,x) : Plane) :=
    prod_mem_nhds (Icc_mem_nhds (neg_lt_zero.mpr hh) hh) hx
  have hu : (fun p => localTilt d (4+d) (unshift (1/chi γ b) p)) = id := by
    rw [← hd]
    funext p
    ext <;> simp [localTilt,unshift] <;> ring
  have h₁ := hw _ (mem_of_mem_nhds hK)
  have h₂ := safe_push (B := 4+d) (w := (0,x)) (z := z) hg hs he hr hk
    (Or.inr rfl) (by rw [congrFun hu (0,x)]; exact h₁)
  simp only [show ∀ p, localTilt d (4+d) (unshift (1/chi γ b) p) = p from congrFun hu] at h₂
  refine decode_jet (z := z) (S := S) (d := d) (r := r) hg hr hy h₂ ?_ ?_
  · filter_upwards [hx] with u h using (hi u h).trans (hv u).symm
  · filter_upwards [hK] with p h using (hw p h).2 true

end Glass.Tilt

