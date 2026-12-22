import Next.TiltDeviation
import Paper.Sections.Inverse

open Set Real
namespace Glass.Tilt

variable {γ a b t T r d q₀ v₀ : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

/-- The only prescribed trace is on the portion of Γ to the left
of a. AcousticAt is imposed in the original physical variables. -/
theorem propagate (hg : 1 < γ) (hr : 0 < r) (hr' : r ≤ 1) (hd : r < d)
    (hs : Antitone S)
    (he : ∀ p ∈ fan a b t T d r, AcousticAt γ q v S p)
    (hc : ∀ p ∈ fan a b t T d r, 1 / acousticC γ (q (p.2,p.1)) (S p.1) < r)
    (hb : ∀ x ≤ a, q (t-d*(x-a),x) = q₀ ∧ v (t-d*(x-a),x) = v₀) :
    ∀ p ∈ fan a b t T d r, q (p.2,p.1) = q₀ ∧ v (p.2,p.1) = v₀ := by
  have hw (i) : ContinuousOn (deviation γ q₀ v₀ q v S i) (fan a b t T d r) := by
    intro p hp
    obtain ⟨hq,hv,hS,_⟩ := he p hp
    have hq' : ContinuousAt (fun y : Plane => q (y.2,y.1)) p :=
      hq.continuousAt.comp (f := fun y : Plane => (y.2,y.1)) (continuous_snd.prodMk continuous_fst).continuousAt
    have hv' : ContinuousAt (fun y : Plane => v (y.2,y.1)) p :=
      hv.continuousAt.comp (f := fun y : Plane => (y.2,y.1)) (continuous_snd.prodMk continuous_fst).continuousAt
    have hs' : ContinuousAt (fun y : Plane => S y.1) p :=
      hS.continuousAt.comp continuous_fst.continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold deviation
    simp only [zInvariant_eq hg,zGap,gasH]
    let Q := fun y : Plane => q (y.2,y.1)
    let V := fun y : Plane => v (y.2,y.1)
    let U := fun y : Plane => S y.1
    change ContinuousAt Q p at hq'
    change ContinuousAt V p at hv'
    change ContinuousAt U p at hs'
    change ContinuousAt (fun p => V p + orientation i *
      (exp (alpha γ * Q p + beta γ * U p) / (√γ * alpha γ)) -
      (v₀ + orientation i * (exp (alpha γ * q₀ + beta γ * U p) / (√γ * alpha γ)))) p
    fun_prop
  have ha (p : Plane) (_ : p ∈ fan a b t T d r) : beta γ * deriv S p.1 / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (beta_pos hg).le hs.deriv_nonpos) (by norm_num)
  have hz := fan_zero hr hr' hd hw ha
    (by
      intro i p _ hx ht
      obtain ⟨h₁,h₂⟩ := hb p.1 hx
      rw [ht] at h₁ h₂
      simp [deviation,h₁,h₂])
    (by
      intro i p hp _
      let s := orientation i / acousticC γ (q (p.2,p.1)) (S p.1)
      let τ := fun y : ℝ => p.2 + s*(y-p.1)
      have hτ : τ p.1 = p.2 := by simp [τ]
      have hder : HasDerivAt τ s p.1 := by
        simpa [τ] using (((hasDerivAt_id' p.1).sub_const p.1).const_mul s).const_add p.2
      refine ⟨τ,s,hτ,hder.hasDerivWithinAt,?_,
        (deviation_along hg (he p hp) i q₀ v₀ hτ hder).hasDerivWithinAt⟩
      have ho : |orientation i| = 1 := by cases i <;> simp [orientation]
      unfold s
      rw [abs_div,ho,abs_of_pos (acousticC_pos hg _ _)]
      exact hc p hp)
  exact fun p hp => deviation_zero hg (fun i => hz i p hp)

end Glass.Tilt
