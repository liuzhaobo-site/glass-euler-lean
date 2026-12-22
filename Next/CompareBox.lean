import Next.InitialBox
import Next.CompareTrace
import Next.DecodeJet

/-! §6.2. The additional initial edge of a restarted layer has the prescribed state. -/
open Set
namespace Glass.Tilt

variable {γ d r x₀ ℓ τ : ℝ} {S : ℝ → ℝ} {I : Set ℝ}
  {e : OpenPartialHomeomorph State State} {z w : Bool → Plane → ℝ} {V : ℝ → State}

theorem compare_box (hg : 1 < γ) (hs : ContDiff ℝ 2 S)
    (hk : r < d) (hl : 0 < ℓ) (ht : 0 < τ) (hu : τ ≤ (d-r)*ℓ/4)
    (hx : Icc (x₀-ℓ) x₀ ⊆ I)
    (hw : ∀ p ∈ startBox I ((d-r)*ℓ), safeAt γ d r d S e.source w p)
    (hz : ∀ p : Plane, p.1 ∈ Icc 0 τ → p.2 ∈ Icc (x₀-ℓ) x₀ →
      safeAt γ d r r S e.source z p)
    (hb : ∀ i, ∀ x ∈ Icc (x₀-ℓ) x₀, z i (0,x) = w i ((d-r)*(x-x₀),x))
    (hi : ∀ x ∈ I, e (decode γ S (pointArgs w true (0,x))) = V x) :
    ∀ x, (d-r)*(x₀-x) ∈ Icc 0 τ →
      e (decode γ S (pointArgs z true ((d-r)*(x₀-x),x))) = V x := by
  have he : ∀ x, (d-r)*(x₀-x) ∈ Icc 0 τ → ∀ i,
      z i ((d-r)*(x₀-x),x) = w i (0,x) := by
    refine compare_trace hg hs hk hl ht hu ?_ ?_ hb
    · intro p hp
      obtain ⟨ht',hx',_⟩ := leftCone_bounds hk hl hu hp
      obtain ⟨hd,hv⟩ := hz p ht' hx'
      exact ⟨hd,fun i => ⟨(hv i).1,(hv i).2.1⟩⟩
    · intro p hp
      obtain ⟨_,hx',hσ⟩ := leftCone_bounds hk hl hu hp
      obtain ⟨hd,hv⟩ := hw (p.1+(d-r)*(p.2-x₀),p.2) ⟨abs_le.mp hσ,hx hx'⟩
      exact ⟨hd,fun i => ⟨(hv i).1,(hv i).valid hk⟩⟩
  intro x htime
  have hpos := sub_pos.mpr hk
  have hx' : x ∈ Icc (x₀-ℓ) x₀ := by
    refine ⟨le_of_mul_le_mul_left ?_ hpos,
      sub_nonneg.mp (nonneg_of_mul_nonneg_right htime.1 hpos)⟩
    linarith only [htime.2,hu,mul_pos hpos hl]
  have hargs : pointArgs z true ((d-r)*(x₀-x),x) = pointArgs w true (0,x) := by
    simp only [pointArgs,he x htime]
  rw [hargs,hi x (hx hx')]

end Glass.Tilt
