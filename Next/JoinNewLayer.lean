import Next.GlueWedge
import Next.JetKernel
import Next.RestartGeometry
import Next.SafeTube

open Set
namespace Glass.ForwardGrid

/-- A safe solution in the new slope coordinates extends the old solution
when it has the old top trace and the additional part of the initial trace. -/
theorem join_new_layer {γ b d r T ℓ τ : ℝ} {e : OpenPartialHomeomorph State State}
    {S : ℝ → ℝ} {V : ℝ → State} {Y : Tilt.Plane → State} {z : Bool → Tilt.Plane → ℝ}
    (hg : 1 < γ) (he : ∀ x, e x = gammaFlux γ b x)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (hd : d = 1/chi γ b) (hk : r < d) (hrp : 0 < r) (hT : 4 < T)
    (hE : edge T d r < 1) (hl : 0 < ℓ) (ht : 0 < τ) (hu : τ ≤ (d-r)*ℓ/4)
    (hs : ContDiff ℝ 2 S) (hv : ContDiff ℝ 1 V)
    (ho : evolves γ d r T e.symm V Y)
    (hb : ∀ p ∈ wedge T d r, Y p ∈ e.target ∧ 1/EulerSound γ (e.symm (Y p)) < r)
    (hz : ∀ p : Tilt.Plane, p.1 ∈ Icc 0 τ → p.2 ∈ Icc (edge T d r-ℓ) 1 →
      Tilt.safeAt γ d r r S e.source z p)
    (htop : ∀ x ∈ Icc (edge T d r) 1,
      e (Tilt.decode γ S (Tilt.pointArgs z true (0,x))) = Y ((d-r)*(x-edge T d r),x))
    (hi : ∀ x, (d-r)*(edge T d r-x) ∈ Icc 0 τ →
      e (Tilt.decode γ S (Tilt.pointArgs z true ((d-r)*(edge T d r-x),x))) = V x) :
    ∃ Y', evolves γ d r (T+τ) e.symm V Y' ∧ EqOn Y' Y (wedge T d r) := by
  let Q := fun w : Tilt.Plane => Tilt.localTilt r (T+r) (Tilt.unshift (1/chi γ b) w)
  let Z := fun w => e (Tilt.decode γ S (Tilt.pointArgs z true (Q w)))
  have hheight : (d-r)*(1-edge T d r) = T-4 := by
    simpa only [sub_self,mul_zero,zero_add] using
      (edge_wedge hk hT (left_mem_Icc.mpr hE.le)).2
  have hq (w : Tilt.Plane) : Q w = (w.1+(d-r)*(edge T d r-w.2),w.2) := by
    apply Prod.ext
    · change w.1+(4+1/chi γ b*(1-w.2))-(T+r-r*w.2) = w.1+(d-r)*(edge T d r-w.2)
      rw [← hd]
      linarith only [hheight]
    · rfl
  have hnew (w : Tilt.Plane) (hw : w ∈ wedge (T+τ) d r)
      (htime : T-4 ≤ w.1+(d-r)*(1-w.2)) : Tilt.TiltedAt γ e.symm Z w := by
    obtain ⟨h₁,h₂⟩ := layer_bounds hk hl hu hw htime
    have hsafe : Tilt.safeAt γ d r r S e.source z (Q w) := by
      rw [hq]
      exact hz _ h₁ h₂
    exact Tilt.safe_push (B := T+r) (w := w) hg hs he hr hk (Or.inl rfl) hsafe
  let top := fun x : ℝ => ((d-r)*(x-edge T d r),x)
  have hshift (x : ℝ) : Tilt.shift (1/chi γ b) (T+r*(1-x),x) = top x := by
    apply Prod.ext
    · change T+r*(1-x)-(4+1/chi γ b*(1-x)) = (d-r)*(x-edge T d r)
      rw [← hd]
      linarith only [hheight]
    · rfl
  have htrace (x : ℝ) (hx : x ∈ Icc (edge T d r) 1) : Y (top x) = Z (top x) := by
    have h₀ : Q (top x) = (0,x) := by
      rw [hq]
      apply Prod.ext
      · change (d-r)*(x-edge T d r)+(d-r)*(edge T d r-x) = 0
        ring
      · rfl
    unfold Z
    rw [h₀]
    exact (htop x hx).symm
  have hjet (x : ℝ) (hx : x ∈ Icc (edge T d r) 1) :
      fderiv ℝ Y (top x) = fderiv ℝ Z (top x) := by
    rw [← hshift]
    refine Tilt.common_tilted_jet (T := T) (Y := Y) (Z := Z) hg he hr hE hrp ?_ x hx
    intro y hy w
    have hw : w = top y := hshift y
    rw [hw]
    obtain ⟨hp,ht'⟩ := edge_wedge hk hT hy
    have hm : top y ∈ wedge (T+τ) d r := wedge_mono (le_add_of_nonneg_right ht.le) hp
    exact ⟨htrace y hy, (hb _ hp).1, ho.2 _ hp, hnew _ hm ht'.symm.le, (hb _ hp).2⟩
  refine glue_wedge hT hk ht hv ho hnew ?_ ?_
  · intro p hp ht'
    obtain ⟨hx,htime⟩ := edge_eq hk hp ht'
    have hpoint : top p.2 = p := Prod.ext htime.symm rfl
    rw [← hpoint]
    exact ⟨htrace _ hx,hjet _ hx⟩
  · intro x hx hx'
    have ht' : T-4 ≤ ((0,x) : Tilt.Plane).1+(d-r)*(1-(0,x).2) := by
      simpa only [zero_add] using hx'
    have hmem : (d-r)*(edge T d r-x) ∈ Icc 0 τ := by
      simpa only [zero_add] using (layer_bounds hk hl hu hx ht').1
    have h₀ : Q (0,x) = ((d-r)*(edge T d r-x),x) := by
      rw [hq]
      simp only [zero_add]
    unfold Z
    rw [h₀]
    exact hi x hmem

end Glass.ForwardGrid
