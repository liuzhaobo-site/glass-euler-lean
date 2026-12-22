import Next.LocalStep

/-! §6.2. Geometry in tilted coordinates (time, material position). -/
noncomputable section
open Set
namespace Glass.ForwardGrid

/-- Intersection of the old upper edge with the initial line. -/
def edge (T d r : ℝ) := 1 - (T-4)/(d-r)

variable {T d r ℓ τ x : ℝ} {p : Tilt.Plane}

private theorem edge_height (hk : r < d) (T : ℝ) :
    (d-r)*(1-edge T d r) = T-4 := by
  rw [edge,sub_sub_cancel,mul_div_cancel₀ _ (sub_pos.mpr hk).ne']

theorem edge_bounds (hk : r < d) (hT : 4 < T) (hU : T < 12) (hℓ : ℓ ≤ 1) :
    -(8/(d-r)) < edge T d r - ℓ ∧ edge T d r < 1 := by
  have hpos := sub_pos.mpr hk
  have hu := div_lt_div_of_pos_right (show T-4 < 8 by linarith only [hU]) hpos
  unfold edge
  exact ⟨by linarith only [hu,hℓ], sub_lt_self _ (div_pos (sub_pos.mpr hT) hpos)⟩

theorem edge_wedge (hk : r < d) (hT : 4 < T) (hx : x ∈ Icc (edge T d r) 1) :
    ((d-r)*(x-edge T d r),x) ∈ wedge T d r ∧
      (d-r)*(x-edge T d r)+(d-r)*(1-x) = T-4 := by
  have he : (d-r)*(x-edge T d r)+(d-r)*(1-x) = T-4 := by
    linarith only [edge_height hk T]
  have htime : 0 ≤ (d-r)*(x-edge T d r) := by
    rcases hx.2.eq_or_lt with h|_
    · rw [h,edge_height hk T]
      exact (sub_pos.mpr hT).le
    · exact mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hx.1)
  exact ⟨⟨hx.2,htime,(eq_sub_of_add_eq he).le⟩,he⟩

theorem layer_bounds (hk : r < d) (hl : 0 < ℓ) (hu : τ ≤ (d-r)*ℓ/4)
    (hp : p ∈ wedge (T+τ) d r) (htop : T-4 ≤ p.1+(d-r)*(1-p.2)) :
    p.1+(d-r)*(edge T d r-p.2) ∈ Icc 0 τ ∧
      p.2 ∈ Icc (edge T d r-ℓ) 1 := by
  have hpos := sub_pos.mpr hk
  have he := edge_height hk T
  have ht : p.1+(d-r)*(edge T d r-p.2) ∈ Icc 0 τ :=
    ⟨by linarith only [htop,he],by linarith only [hp.2.2,he]⟩
  refine ⟨ht,le_of_mul_le_mul_left ?_ hpos,hp.1⟩
  linarith only [ht.2,hu,mul_pos hpos hl,hp.2.1]

theorem edge_eq (hk : r < d) (hp : p ∈ wedge T d r)
    (htop : p.1+(d-r)*(1-p.2) = T-4) :
    p.2 ∈ Icc (edge T d r) 1 ∧ p.1 = (d-r)*(p.2-edge T d r) := by
  have he : p.1 = (d-r)*(p.2-edge T d r) := by linarith only [edge_height hk T,htop]
  have hn : 0 ≤ (d-r)*(p.2-edge T d r) := hp.2.1.trans_eq he
  exact ⟨⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (sub_pos.mpr hk)),hp.1⟩,he⟩

end Glass.ForwardGrid
