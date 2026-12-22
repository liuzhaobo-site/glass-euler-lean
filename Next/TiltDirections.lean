import Next.TiltSecant
import Next.TiltBarrier
import Paper.Sections.Inverse

noncomputable section
open Real Set
namespace Glass.Tilt

def sound (γ : ℝ) (q : Plane → ℝ) (S : ℝ → ℝ) (p : Plane) :=
  acousticC γ (q (p.2,p.1)) (S p.1)

def speed (γ : ℝ) (q : Plane → ℝ) (S : ℝ → ℝ) (i : Bool) (p : Plane) :=
  orientation i / sound γ q S p

def Z (γ : ℝ) (q v : Plane → ℝ) (S : ℝ → ℝ) (i : Bool) (p : Plane) :=
  zInvariant γ (orientation i) (q (p.2,p.1)) (v (p.2,p.1)) (S p.1)

variable {γ : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ} {p : Plane}

theorem regular_speed (hg : 1 < γ) (hq : ContDiffAt ℝ 1 q (p.2,p.1))
    (hs : ContDiffAt ℝ 1 S p.1) (i : Bool) :
    ContDiffAt ℝ 1 (speed γ q S i) p := by
  have hq' : ContDiffAt ℝ 1 (fun y : Plane => q (y.2,y.1)) p :=
    hq.comp (f := fun y : Plane => (y.2,y.1)) p (by fun_prop)
  have hs' : ContDiffAt ℝ 1 (fun y : Plane => S y.1) p := hs.comp p (by fun_prop)
  have hc : ContDiffAt ℝ 1 (sound γ q S) p := by
    unfold sound acousticC cOut
    exact contDiffAt_const.mul (((contDiffAt_const.mul
      (contDiffAt_const.add hq')).sub (hs'.div_const _)).exp)
  exact contDiffAt_const.div hc (acousticC_pos hg _ _).ne'

theorem AcousticAt.z_cont (h : AcousticAt γ q v S p) (hg : 1 < γ) (i : Bool) :
    ContinuousAt (Z γ q v S i) p := by
  obtain ⟨hq,hv,hS,_⟩ := h
  let Q := fun y : Plane => q (y.2,y.1)
  let V := fun y : Plane => v (y.2,y.1)
  let U := fun y : Plane => S y.1
  have hq' : ContinuousAt Q p := hq.continuousAt.comp
    (f := fun y : Plane => (y.2,y.1)) (continuous_snd.prodMk continuous_fst).continuousAt
  have hv' : ContinuousAt V p := hv.continuousAt.comp
    (f := fun y : Plane => (y.2,y.1)) (continuous_snd.prodMk continuous_fst).continuousAt
  have hs' : ContinuousAt U p := hS.continuousAt.comp continuous_fst.continuousAt
  unfold Z
  simp only [zInvariant_eq hg,zGap,gasH]
  change ContinuousAt (fun p => V p + orientation i *
    (exp (alpha γ * Q p + beta γ * U p) / (√γ * alpha γ))) p
  fun_prop

theorem AcousticAt.z_along (h : AcousticAt γ q v S p) (hg : 1 < γ) (i : Bool) :
    HasDerivAt (fun x => Z γ q v S i (x,tangent p.1 p.2 (speed γ q S i p) x))
      (beta γ * deriv S p.1 / 2 * (Z γ q v S i p - Z γ q v S (!i) p)) p.1 := by
  obtain ⟨hq,hv,hs,hP,hV⟩ := h
  have hi : orientation i = -1 ∨ orientation i = 1 := by cases i <;> simp [orientation]
  have h₁ := tilt_riemann_physical hg hi (x := p.1)
    (Γ := tangent p.1 p.2 (speed γ q S i p)) (S := S) (c := sound γ q S p)
    (q := q) (v := v) (by rw [tangent_at]; rfl) (tangent_deriv _ _ _)
    (by rwa [tangent_at]) (by rwa [tangent_at]) hs.hasDerivAt
    (by rwa [tangent_at]) (by rw [tangent_at]; exact hV)
  rw [tangent_at] at h₁
  unfold Z
  rw [orientation_neg]
  exact h₁

theorem AcousticAt.z_time (h : AcousticAt γ q v S p) (hg : 1 < γ) (i : Bool) :
    DifferentiableAt ℝ (fun u => Z γ q v S i (p.1,u)) p.2 := by
  have ht := (hasDerivAt_id' p.2).prodMk (hasDerivAt_const p.2 p.1)
  exact (zInvariant_deriv hg (h.1.hasFDerivAt.comp_hasDerivAt p.2 ht)
    (h.2.1.hasFDerivAt.comp_hasDerivAt p.2 ht) (orientation i) (S p.1)).differentiableAt

end Glass.Tilt
