import Next.ProfileDiagonal
import Next.InvariantCoordinates
import Next.TiltedDirection
import Next.RiemannAcoustic

noncomputable section
open Real Filter Set
open scoped Topology
namespace Glass.Tilt

def localQ (γ a b : ℝ) (S : ℝ → ℝ) (z : Bool → Plane → ℝ) (p : Plane) :=
  gapPressure γ (S p.2) (z true (localTilt a b p)) (z false (localTilt a b p))

def localV (a b : ℝ) (z : Bool → Plane → ℝ) (p : Plane) :=
  gapSpeed (z true (localTilt a b p)) (z false (localTilt a b p))

def gapAt (z : Bool → Plane → ℝ) (p : Plane) := z false p < z true p

variable {γ a b : ℝ} {p : Plane} {S : ℝ → ℝ} {z : Bool → Plane → ℝ}

theorem localTilt_smooth (a b : ℝ) : ContDiff ℝ 1 (localTilt a b) := by
  unfold localTilt
  fun_prop

theorem recovered_eq (hg : 1 < γ) (hz : gapAt z (localTilt a b p)) (i : Bool) :
    zInvariant γ (orientation i) (localQ γ a b S z p) (localV a b z p) (S p.2) =
      z i (localTilt a b p) := by
  obtain ⟨hp,hm⟩ := gapCoordinates (S := S p.2) hg hz
  cases i
  · exact hm
  · exact hp

theorem recovered_smooth (hg : 1 < γ) (hz : gapAt z (localTilt a b p))
    (hc : ∀ i, ContDiffAt ℝ 1 (z i) (localTilt a b p)) (hs : ContDiffAt ℝ 1 S p.2) :
    ContDiffAt ℝ 1 (localQ γ a b S z) p ∧ ContDiffAt ℝ 1 (localV a b z) p := by
  have hA := (alpha_bounds hg).1
  have hγ := zero_lt_one.trans hg
  have hz' := sub_pos.mpr (show z false (localTilt a b p) < z true (localTilt a b p) from hz)
  have hn : (z true (localTilt a b p)-z false (localTilt a b p))/2 * (√γ*alpha γ) ≠ 0 :=
    by positivity
  have ht (i) := (hc i).comp p (localTilt_smooth a b).contDiffAt
  have hS : ContDiffAt ℝ 1 (fun w : Plane => S w.2) p :=
    hs.comp p contDiffAt_snd
  constructor
  · exact ((((((ht true).sub (ht false)).div_const 2).mul (contDiffAt_const (c := √γ*alpha γ))).log hn).sub
      ((contDiffAt_const (c := beta γ)).mul hS)).div_const (alpha γ)
  · exact ((ht true).add (ht false)).div_const 2

theorem recovered_RI (hg : 1 < γ) (hz : gapAt z (localTilt a b p))
    (hc : ∀ i, ContDiffAt ℝ 1 (z i) (localTilt a b p)) (i : Bool)
    (hd :
      let c := acousticC γ (localQ γ a b S z p) (S p.2)
      let L := a + orientation i / c
      L ≠ 0 ∧ fderiv ℝ (z i) (localTilt a b p) (1,1/L) =
        1/L*(beta γ * deriv S p.2/2 *
          (z i (localTilt a b p) - z (!i) (localTilt a b p)))) :
    RIAt γ (localQ γ a b S z) (localV a b z) S p (orientation i) := by
  let u := orientation i / acousticC γ (localQ γ a b S z p) (S p.2)
  let path := fun y => (p.1+u*(y-p.2),y)
  have hp : path p.2 = p := by simp [path]
  have hpath : Continuous path := by unfold path; fun_prop
  have he : ∀ᶠ r in 𝓝 (localTilt a b p), gapAt z r :=
    (hc false).continuousAt.eventually_lt (hc true).continuousAt hz
  have hr : Tendsto (fun y => localTilt a b (path y)) (𝓝 p.2) (𝓝 (localTilt a b p)) := by
    simpa only [Function.comp_def,hp] using
      ((localTilt_smooth a b).continuous.comp hpath).tendsto p.2
  have ht := tilted_direction (u := u) ((hc i).differentiableAt one_ne_zero) hd.1 hd.2
  unfold RIAt
  dsimp only
  rw [← orientation_neg,recovered_eq hg hz i,recovered_eq hg hz (!i)]
  refine ht.congr_of_eventuallyEq ?_
  filter_upwards [hr.eventually he] with y hy
  exact recovered_eq hg (S := S) (p := path y) hy i

end Glass.Tilt

