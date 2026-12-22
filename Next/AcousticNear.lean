import Next.InitialCoordinates

open MeasureTheory Set Filter
open scoped ENNReal
namespace Glass

/-- Isometric padding of the Euclidean log pressure and velocity pair. -/
noncomputable def soundPair (γ : ℝ) (u : State) : State :=
  triple (Real.log (pressure γ u)) (u 1) 0

theorem small_rep {ρ : ℝ} {p : State} {f : Profile} (hρ : 0 ≤ ρ) (hf : Near 1 p ρ f) :
    ∃ g : Profile, SliceEq 1 f g ∧ (∀ x, ‖g x - p‖ ≤ ρ) ∧
      eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal (2*ρ) := by
  rcases hρ.eq_or_lt with e|h
  · subst ρ
    refine ⟨fun _ => p,?_,by simp,?_⟩
    · have hl : eLpNorm (fun x => f x - p) ∞ (dx 1) ≤ 0 :=
        ((le_add_right le_rfl).trans hf.2).trans_eq (by simp)
      unfold SliceEq
      filter_upwards [enorm_ae_le_eLpNormEssSup (fun x => f x - p) (dx 1)] with x hx
      have hz := (hx.trans eLpNormEssSup_le_eLpNorm_top).trans hl
      exact sub_eq_zero.mp (by simpa using hz)
    · rw [eVariationOn.constant_on (by simp [Set.Subsingleton])]
      exact bot_le
  obtain ⟨g,he,a,ha,hb,hg,hv⟩ := near_rep h h hf
  exact ⟨g,he,fun x => (hg x).trans hb,
    hv.trans (ENNReal.ofReal_le_ofReal (by linarith only [ha]))⟩

theorem near_components {ρ : ℝ} {p : State} {f : Profile} (hρ : 0 ≤ ρ)
    (hf : Near 1 p ρ f) (i : Fin 3) :
    ∃ r : ℝ → ℝ, (fun x => f x i) =ᵐ[dx 1] r ∧ InitialScalar r (p i) (2*ρ) := by
  obtain ⟨g,he,hb,hv⟩ := small_rep hρ hf
  refine ⟨fun x => g x i,?_,?_,?_⟩
  · unfold SliceEq at he
    filter_upwards [he] with x hx
    rw [hx]
  · intro x _
    exact (PiLp.norm_apply_le (g x-p) i).trans ((hb x).trans (by linarith only [hρ]))
  · have hL : LipschitzWith 1 (fun u : State => u i) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
      exact PiLp.norm_apply_le (x-y) i
    have h := hL.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ g (Ioo 0 1))
    rw [ENNReal.coe_one,one_mul] at h
    exact h.trans hv

end Glass

