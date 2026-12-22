import Next.RetimeDiagonal
import Next.ConeUnique

/-! §6.2. On the incoming part of the new layer the solution agrees
with the original initial data, by comparison in the left cone. -/
open Set
namespace Glass.Tilt

variable {γ d r x₀ ℓ τ : ℝ} {S : ℝ → ℝ} {z w : Bool → Plane → ℝ}

theorem leftCone_bounds (hk : r < d) (hl : 0 < ℓ) (hu : τ ≤ (d-r)*ℓ/4)
    {p : Plane} (hp : p ∈ leftCone (x₀-ℓ) x₀ τ (2/(d-r))) :
    p.1 ∈ Icc 0 τ ∧ p.2 ∈ Icc (x₀-ℓ) x₀ ∧
      |p.1+(d-r)*(p.2-x₀)| ≤ (d-r)*ℓ := by
  have hpos := sub_pos.mpr hk
  have hv : 0 ≤ 2/(d-r) := div_nonneg (by norm_num) hpos.le
  have hx : x₀-ℓ ≤ p.2 :=
    (le_add_of_nonneg_right (mul_nonneg hv hp.1.1)).trans hp.2.1
  refine ⟨hp.1,⟨hx,hp.2.2⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · have hleft : -ℓ ≤ p.2-x₀ := by linarith only [hx]
    linarith only [hp.1.1,mul_le_mul_of_nonneg_left hleft hpos.le]
  · have hright := mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hp.2.2)
    linarith only [hp.1.2,hright,hu,mul_pos hpos hl]

theorem compare_trace (hg : 1 < γ) (hs : ContDiff ℝ 2 S)
    (hk : r < d) (hl : 0 < ℓ) (ht : 0 < τ) (hu : τ ≤ (d-r)*ℓ/4)
    (hz : ∀ p ∈ leftCone (x₀-ℓ) x₀ τ (2/(d-r)),
      diagonalAt (gasVelocity γ r S) z p ∧ ∀ i,
        validArgs γ r S i (pointArgs z i p) ∧
        (gasVelocity γ r S i (pointArgs z i p)).1 < 2/(d-r))
    (hw : ∀ p ∈ leftCone (x₀-ℓ) x₀ τ (2/(d-r)),
      let p' := (p.1+(d-r)*(p.2-x₀),p.2)
      diagonalAt (gasVelocity γ d S) w p' ∧ ∀ i,
        validArgs γ r S i (pointArgs w i p') ∧ validArgs γ d S i (pointArgs w i p'))
    (hb : ∀ i, ∀ x ∈ Icc (x₀-ℓ) x₀, z i (0,x) = w i ((d-r)*(x-x₀),x)) :
    ∀ x, (d-r)*(x₀-x) ∈ Icc 0 τ → ∀ i, z i ((d-r)*(x₀-x),x) = w i (0,x) := by
  let K := leftCone (x₀-ℓ) x₀ τ (2/(d-r))
  let W := fun i (p : Plane) => w i (p.1+(d-r)*(p.2-x₀),p.2)
  have hpos := sub_pos.mpr hk
  have heq : ∀ i, EqOn (z i) (W i) K := by
    refine cone_unique (F := gasVelocity γ r S) (div_nonneg (by norm_num) hpos.le)
      (fun p hp => (hz p hp).1) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h,hv⟩ := hw p hp
      exact retime_diagonal (p := p) (x₀ := x₀) (d := d) (z := w) h
        (fun i => (hv i).2) (fun i => (hv i).1)
    · intro i p hp
      exact ⟨gasVelocity_reg hg hs i ((hz p hp).2 i).1,
        gasVelocity_reg hg hs i ((hw p hp).2 i).1⟩
    · intro i x hx
      simpa only [W,zero_add] using hb i x hx
    · intro i p hp
      obtain ⟨hv,hu'⟩ := (hz p hp).2 i
      exact ⟨(one_div_pos.mpr hv.2).le,hu'.le⟩
  intro x hx i
  have hmem : ((d-r)*(x₀-x),x) ∈ K := by
    refine ⟨hx,?_,sub_nonneg.mp (nonneg_of_mul_nonneg_right hx.1 hpos)⟩
    change x₀-ℓ+2/(d-r)*((d-r)*(x₀-x)) ≤ x
    rw [← mul_assoc,div_mul_cancel₀ _ hpos.ne']
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hx.2,hu,ht,mul_pos hpos hl]
  have he := heq i hmem
  simpa only [W,show (d-r)*(x₀-x)+(d-r)*(x-x₀) = 0 by ring] using he

end Glass.Tilt
