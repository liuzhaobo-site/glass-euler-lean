import Slope12
import Sampling12
import Next.TiltPropagate
import Next.TiltStrip

open Set
namespace Glass.Tilt

/-- It suffices to have the solution for times from Γ to Γ+6
on a finite interval (whose length may depend on the speed gap). -/
theorem finite_terminal12 {γ r d q₀ v₀ : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}
    (hg : 1 < γ) (hr : 0 < r) (hrd : r < d) (hd : d ≤ 1)
    (hs : Antitone S)
    (he : ∀ x ∈ Icc (1-6/(d-r)) (1:ℝ), ∀ u ∈ Icc (6+d*(1-x)) (12+d*(1-x)),
      AcousticAt γ q v S (x,u) ∧ 1 / sound γ q S (x,u) < r)
    (hb : ∀ x ≤ (-1/4:ℝ), q (6+d*(1-x),x) = q₀ ∧ v (6+d*(1-x),x) = v₀) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (6+d*(1+1/4)+x+1/4) 12,
      q (u,x) = q₀ ∧ v (u,x) = v₀ := by
  let t := 6+d*(1+1/4)
  let T := 12+r*(1+1/4)
  let K := fan (-1/4) 1 t T d r
  have heq (y : ℝ) : t-d*(y-(-1/4)) = 6+d*(1-y) := by unfold t; ring
  have hcut (y : ℝ) : T-r*(y-(-1/4)) = 12+r*(1-y) := by unfold T; ring
  have hsol (p : Plane) (hp : p ∈ K) : AcousticAt γ q v S p ∧ 1 / sound γ q S p < r := by
    obtain ⟨hx,hlo,_,hhi⟩ := hp
    rw [heq] at hlo
    rw [hcut] at hhi
    have hl : 1-p.1 ≤ 6/(d-r) := (le_div_iff₀ (sub_pos.mpr hrd)).mpr
      (by linarith only [hlo,hhi])
    have hu := mul_le_mul_of_nonneg_right hrd.le (sub_nonneg.mpr hx)
    exact he _ ⟨by linarith only [hl],hx⟩ _ ⟨hlo,by linarith only [hhi,hu]⟩
  intro x hx u hu
  have hx' : (x,u) ∈ K := by
    refine ⟨hx.2,?_,?_,?_⟩
    · change t-d*(x-(-1/4)) ≤ u
      rw [heq]
      linarith only [hu.1,hx.1,mul_nonneg (hr.trans hrd).le hx.1,hr.trans hrd]
    · change t+(x-(-1/4)) ≤ u
      unfold t
      linarith only [hu.1]
    · change u ≤ T-r*(x-(-1/4))
      rw [hcut]
      exact hu.2.trans (le_add_of_nonneg_right (mul_nonneg hr.le (sub_nonneg.mpr hx.2)))
  exact propagate hg hr (hrd.le.trans hd) hrd hs
    (fun p hp => (hsol p hp).1) (fun p hp => (hsol p hp).2)
    (fun y hy => by rw [heq]; exact hb y hy) (x,u) hx'

end Glass.Tilt

open Real MeasureTheory
namespace Glass.New12

/-- Propagation down the finite strip to the actual stationary slice at twelve. -/
theorem grid_terminal {γ b r : ℝ} {n : ℕ} {q v : Tilt.Plane → ℝ}
    {Q V S : CellMeans n} {u : Fin (n+1) → ℝ × ℝ} {c : ℝ}
    (g : MatchedGrid γ b c u Q V S) (hg : 1 < γ)
    (hr : 0 < r) (hrd : r < 1/chi γ b) (hd : 1/chi γ b ≤ 1)
    (hq : ∀ x, exp (q (6+1/chi γ b*(1-x),x)) = middleInterp (press Q) x)
    (hv : ∀ x, v (6+1/chi γ b*(1-x),x) = middleInterp V x)
    (he : ∀ x ∈ Icc (1-6/(1/chi γ b-r)) (1:ℝ),
      ∀ t ∈ Icc (6+1/chi γ b*(1-x)) (12+1/chi γ b*(1-x)),
        Tilt.AcousticAt γ q v (middleInterp S) (x,t) ∧
        1 / Tilt.sound γ q (middleInterp S) (x,t) < r) :
    let U := fun x => gasState γ (q (12,x)) (v (12,x)) (middleInterp S x)
    SliceEq 1 U (fun x => gasState γ (Q 0) (V 0) (middleInterp S x)) ∧
      StationaryTrace γ U := by
  intro U
  have hl (x : ℝ) (hx : x ≤ -1/4) :
      q (6+1/chi γ b*(1-x),x) = Q 0 ∧ v (6+1/chi γ b*(1-x),x) = V 0 := by
    have ha : x ≤ (3/4)/(n+1:ℝ) := (hx.trans (by norm_num : (-1:ℝ)/4 ≤ 0)).trans (by positivity)
    exact ⟨exp_injective ((hq x).trans (middleInterp_left _ ha)),(hv x).trans (middleInterp_left _ ha)⟩
  have h := Tilt.finite_terminal12 hg hr hrd hd g.entropy_antitone he hl
  have hs : SliceEq 1 U (fun x => gasState γ (Q 0) (V 0) (middleInterp S x)) := by
    unfold SliceEq dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨h₁,h₂⟩ := h x (Ioo_subset_Icc_self hx) 12 ⟨by linarith only [hd,hx.2],le_rfl⟩
    simp [U,h₁,h₂]
  refine ⟨hs,exp (Q 0),V 0,?_⟩
  filter_upwards [hs] with x hx
  rw [hx]
  exact ⟨gasState_pressure hg _ _ _,by simp [gasState,conserved,triple]⟩

end Glass.New12
