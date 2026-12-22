import Next.AcousticNorm
import Next.PackDerivative
import Next.StateTiltDerivative
import Next.CompactSound
import Next.WedgeChain

open Real Set
namespace Glass.ForwardGrid
variable {γ A B : ℝ}

/- At a fixed resolution, a compact physical range and the bounds on
S' and ∂t Z give one C¹ seminorm bound for every nondegenerate wedge. -/
set_option maxHeartbeats 400000 in
theorem jacobian_bound (hg : 1 < γ) (b d : ℝ) (hA : 0 < A) (hB : 0 < B)
    {K : Set State} (hk : IsCompact K) (hp : ∀ u ∈ K, Physical γ u) :
    ∃ J : ℝ, 0 < J ∧ ∀ {T r : ℝ} {U Y : Tilt.Plane → State} {S : ℝ → ℝ},
    4 < T → r < d → (∀ x, |deriv S x| ≤ B) →
    (∀ w ∈ wedge T d r, DifferentiableAt ℝ Y w) →
    (∀ p ∈ Tilt.strip 1 1 4 T d r,
      let q := Tilt.logP γ U
      let v := Tilt.vel U
      U (p.2,p.1) ∈ K ∧ entropy γ (U (p.2,p.1)) = S p.1 ∧
      Tilt.AcousticAt γ q v S p ∧
      (∀ i, deriv (fun y => Tilt.Z γ q v S i (p.1,y)) p.2 ∈ Icc (-A) 0) ∧
      stateTilt γ b (Tilt.pack q v S (p.2,p.1)) = Y (Tilt.shift d (p.2,p.1))) →
    ∀ w ∈ wedge T d r, ‖fderiv ℝ Y w‖ ≤ J := by
  obtain ⟨M,hM,hcs⟩ := compact_sound hg hk hp
  obtain ⟨L,hL,hder⟩ := stateTilt_derivative hg b hk hp
  refine ⟨L * max (max (M*(A*M+A)) (A+A*M)) B * (1+|d|), by positivity, ?_⟩
  intro T r U Y S hT hd hs hY he w hw
  obtain ⟨p,hp',rfl⟩ := wedge_preimage hw
  let q := Tilt.logP γ U
  let v := Tilt.vel U
  let u := U (p.2,p.1)
  obtain ⟨hu,hS,hac,hi,_⟩ := he p hp'
  have hphys := hp (U (p.2,p.1)) hu
  obtain ⟨hc,hc',hpress⟩ := hcs _ hu
  have heq : EulerSound γ u = Tilt.sound γ q S (p.1,p.2) := by
    unfold u
    rw [eulerSound_eq_acoustic hg hphys,hS]
    rfl
  rw [heq] at hc hc'
  have hP : 1 / exp (q (p.2,p.1)) ≤ M := by
    rw [show exp (q (p.2,p.1)) = pressure γ u from exp_log hphys.2]
    exact hpress
  obtain ⟨hq,hv⟩ := Tilt.AcousticAt.op_bounds (x := p.1) (t := p.2)
    (q := q) (v := v) (S := S) hg hac hA.le hM hc hc' hP hi
  obtain ⟨hf,hf'⟩ := Tilt.pack_bound (q := q) (v := v) (S := S) (z := (p.2,p.1))
    hac.1 hac.2.1 hac.2.2.1 hq hv (hs p.1)
  refine wedge_chain (g := stateTilt γ b) (f := Tilt.pack q v S) hT hd
    (fun z hz => (he z hz).2.2.2.2) hp' (hY _ hw) hf (stateTilt_diff hg b _) ?_ hf'
  have h := hder _ hu
  rw [hS] at h
  exact h

end Glass.ForwardGrid
