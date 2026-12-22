import Next.AcousticNear
import Next.SampleTail

open Set Real
namespace Glass

private theorem sound_diff (γ : ℝ) (u v : State) :
    ‖soundPair γ u - soundPair γ v‖ ≤
      |log (pressure γ u)-log (pressure γ v)| + |u 1-v 1| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (log (pressure γ u)-log (pressure γ v))^2 + ((u 1-v 1)^2+((0:ℝ)-0)^2) ≤ _
  rw [add_sq,sq_abs,sq_abs]
  linarith only [show 0 ≤ 2*|log (pressure γ u)-log (pressure γ v)| * |u 1-v 1| by positivity]

theorem sound_step {γ A : ℝ} {g : Profile} {p : State} (hA : 0 ≤ A)
    (hq : InitialScalar (fun x => log (pressure γ (g x))) (log (pressure γ p)) A)
    (hv : InitialScalar (fun x => g x 1) (p 1) A) (n : ℕ) :
    (∀ x, ‖soundPair γ (stepTail g p n x) - soundPair γ p‖ ≤ 2*A) ∧
    eVariationOn (soundPair γ ∘ stepTail g p n) univ ≤ ENNReal.ofReal (6*A) := by
  let q := fun x => log (pressure γ (g x))
  let v := fun x => g x 1
  have hb (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ‖soundPair γ (g x)-soundPair γ p‖ ≤ 2*A :=
    (sound_diff γ _ _).trans ((add_le_add (hq.1 x hx) (hv.1 x hx)).trans_eq (by ring))
  have hvar : eVariationOn (soundPair γ ∘ g) (Ioo 0 1) ≤ ENNReal.ofReal (2*A) := by
    rw [two_mul,ENNReal.ofReal_add hA hA]
    refine le_trans ?_ (add_le_add hq.2 hv.2)
    apply iSup_le
    rintro ⟨k,⟨w,hw,hm⟩⟩
    refine le_trans ?_ (add_le_add (eVariationOn.sum_le (f := q) (n := k) hw hm)
      (eVariationOn.sum_le (f := v) (n := k) hw hm))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [edist_dist,dist_eq_norm,Real.norm_eq_abs,Function.comp_apply,q,v]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (sound_diff γ _ _)
  have he : soundPair γ ∘ stepTail g p n = stepTail (soundPair γ ∘ g) (soundPair γ p) n := by
    funext x
    by_cases hx : x ∈ Ioo (0:ℝ) 1 <;> simp [stepTail,hx]
  obtain ⟨h₁,h₂⟩ := stepTail_budget (by positivity) (by positivity)
    (f := soundPair γ ∘ g) (p := soundPair γ p) hb hvar n
  rw [← he] at h₁ h₂
  exact ⟨h₁,h₂.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

end Glass

