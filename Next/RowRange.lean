import Next.SpeedRange
import Next.CurrentControl
import Paper.Sections.BookExistence

/-! §§7.3, 8.4. Choose one neighbourhood where the acoustic bounds
and the pointwise allocation tests hold at the same time. -/
noncomputable section
open Set Real
open scoped Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C K D : ℝ}

theorem SpeedRange.shrink (h : SpeedRange γ r δ C K D) {r' δ' : ℝ}
    (hr : r' ∈ Ioc 0 r) (hd : δ' ∈ Ioc 0 δ) : SpeedRange γ r' δ' C K D := by
  have h₁ : C * δ' + r' ≤ C * δ + r :=
    add_le_add (mul_le_mul_of_nonneg_left hd.2 h.bound.le) hr.2
  have h₂ := mul_le_mul_of_nonneg_left h₁ h.pos.le
  refine ⟨⟨h.toSliceRange.restrict hr hd,h.pos,?_⟩,h.lip_pos,?_,?_⟩
  · intro u v hu hv ha hb
    exact h.inverse u v hu hv (ha.trans h₁) (hb.trans h₁)
  · intro σ hσ u m e hu hn hm he
    exact h.strict σ hσ u m e hu (hn.trans h₂) (hm.trans hd.2) (he.trans hd.2)
  · intro σ hσ u v m m' e e' hu hv hm hm' he he'
    exact h.lip σ hσ u v m m' e e' (hu.trans h₂) (hv.trans h₂)
      (hm.trans hd.2) (hm'.trans hd.2) (he.trans hd.2) (he'.trans hd.2)

structure RowRange (γ r δ C K D : ℝ) : Prop extends SpeedRange γ r δ C K D where
  tests : ∃ V ε : ℝ, δ ≤ 2*V ∧ 2*V ≤ ε ∧
    BookExistence γ (stateMatrix γ (reference γ) 0 0) ε ∧
    ∀ z : ℝ → Glass.State, Continuous (fun x => stateMatrix γ (z x)) →
      (∀ x, ‖stateMatrix γ (z x) - stateMatrix γ (reference γ)‖ ≤ C*δ + r) →
      ColumnControl γ V (stateMatrix γ (reference γ) 0 0) (fun x => stateMatrix γ (z x)) ∧
      ∀ x, stateMatrix γ (z x) 0 0 ∈ Icc (stateMatrix γ (reference γ) 0 0/2)
        (2*stateMatrix γ (reference γ) 0 0)

theorem row_range (hg : 1 < γ) : ∃ r δ C K D, RowRange γ r δ C K D := by
  obtain ⟨R,d,C,K,D,h⟩ := speed_range hg
  obtain ⟨V₀,h₀,ht⟩ := current_control hg
  have hh : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  obtain ⟨ε,_,_,hε,_,_,he,_⟩ := book_existence hg hh
  let V := min V₀ (ε/2)
  have hV : 0 < V := lt_min h₀ (half_pos hε)
  let r := min R (V/2)
  let δ := min d (min (2*V) (V/2/C))
  have hr : r ∈ Ioc 0 R := ⟨lt_min h.radius (half_pos hV),min_le_left _ _⟩
  have hd : δ ∈ Ioc 0 d :=
    ⟨lt_min h.mass (lt_min (by positivity) (div_pos (half_pos hV) h.bound)),min_le_left _ _⟩
  have hm : C * δ + r ≤ V := by
    have hc := (le_div_iff₀ h.bound).mp
      (show δ ≤ V/2/C from (min_le_right _ _).trans (min_le_right _ _))
    have hr' : r ≤ V/2 := min_le_right _ _
    linarith only [hc,hr']
  refine ⟨r,δ,C,K,D,h.shrink hr hd,V,ε,(min_le_right _ _).trans (min_le_left _ _),
    ?_,he,?_⟩
  · have hv : V ≤ ε/2 := min_le_right _ _
    linarith only [hv]
  · intro z hz hn
    exact ht V ⟨hV,min_le_left _ _⟩ z hz (fun x => (hn x).trans hm)

end Glass.LeafTable
