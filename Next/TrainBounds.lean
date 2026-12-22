import Next.TrainScales
import Next.RightGain
import Next.IntervalPassive
import Next.WindowSize

open Set MeasureTheory Filter
open scoped ENNReal
namespace Glass

/-- U uses the translated interval (0,2). The physical point x on the
original observation interval corresponds to x+1 on that interval. -/
def TrialBounds (γ b C : ℝ) (f : Profile) (U : Path) : Prop :=
  let p := reference γ
  let u := fun x => p2 γ (U 4 (x+1)) - p2 γ p
  SliceEq 1 (fun x => U 0 (x+1)) f ∧
  (∀ t ∈ Icc (0:ℝ) 4, Near 1 p (C*b) (fun x => U t (x+1))) ∧
  (∀ t ∈ Icc (0:ℝ) 4, ∃ g : ℝ → ℝ,
    (fun x => entropy γ (U t (x+1)) - entropy γ (f x)) =ᵐ[dx 1] g ∧
    (⨆ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |g x|) + eVariationOn g (Ioo 0 1) ≤
      ENNReal.ofReal (C*b^3)) ∧
  eLpNorm u ∞ (dx 1) + tv2 1 u ≤ ENNReal.ofReal (C*b^2)

theorem train_bounds {γ J Z : ℝ} (hg : 1 < γ) (hj : 1 ≤ J) (hz : 0 < Z) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < C ∧
    ∀ {n : ℕ} {c b : ℝ} {f : Profile} {U : Path} (h : TrainData n c b),
    let p := reference γ
    let g := fun x => train γ b h.w h.z f (x-1)
    let V := initialSize p (fun y => g (2*y))
    let A := initialSize (soundPair γ p) (fun y => soundPair γ (g (2*y)))
    0 < b → b ≤ η → c ≤ 1 → Near 1 p b f →
    SliceEq 2 (U 0) g → Budget 2 8 p (Z*b) U →
    IntervalTracking γ 2 (J*A) (J*V) U p → TrialBounds γ b C f U := by
  obtain ⟨ε,D,he,hD,hr⟩ := interval_passive hg hj
  obtain ⟨η,R,hη,hle,hR,hs⟩ := train_scales hg he
  let C := Z + D*R^3 + D*R^2
  refine ⟨η,C,hη,hle,by unfold C; positivity,?_⟩
  intro n c b f U h p g V A hb hb' hc hf hi hu ht
  obtain ⟨hne,hv,ha⟩ := hs h hb hb' hc hf
  have hv' : initialSize p (windowPath 2 U 0) = V :=
    window_size_congr (by norm_num : (0:ℝ) < 2) hi id p
  have ha' : initialSize (soundPair γ p) (soundPair γ ∘ windowPath 2 U 0) = A :=
    window_size_congr (by norm_num : (0:ℝ) < 2) hi (soundPair γ) (soundPair γ p)
  rw [← hv', ← ha'] at ht
  obtain ⟨_,_,_,h₂,h₃⟩ := hr (by norm_num : (0:ℝ) < 2) le_rfl U
    (near_slice_eq hne (EventuallyEq.symm hi)) ht
  have hA : A ∈ Icc 0 (R*b) := ha
  have hV : V ∈ Icc 0 (R*b) := hv
  have hsub : Icc (0:ℝ) 4 ⊆ Icc 0 8 := Icc_subset_Icc le_rfl (by norm_num)
  have hc₀ : Z ≤ C := by unfold C; linarith [show 0 ≤ D*R^3 by positivity, show 0 ≤ D*R^2 by positivity]
  have hc₂ : D*R^2 ≤ C := by unfold C; linarith [show 0 ≤ D*R^3 by positivity]
  have hc₃ : D*R^3 ≤ C := by unfold C; linarith [show 0 ≤ D*R^2 by positivity]
  refine ⟨train_trace hg hi,?_,?_,?_⟩
  · intro t hmem
    have hu' := right_window_near (hu.2 t (hsub hmem))
    exact ⟨hu'.1,hu'.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc₀ hb.le))⟩
  · intro t hmem
    have hinc := h₂ t (hsub hmem)
    rw [ha'] at hinc
    obtain ⟨v,heq,hm⟩ := right_gain hg hi hinc
    refine ⟨v,heq,hm.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.1 hA.2 3) hD.le).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc₃ (by positivity)
  rw [ha',hv'] at h₃
  refine (right_window_pair (fun x => p2 γ (U 4 x) - p2 γ p)).trans
    (h₃.trans (ENNReal.ofReal_le_ofReal ?_))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hA.2 hD.le) hV.2 hV.1 (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring : D*(R*b)*(R*b) = D*R^2*b^2))
    (mul_le_mul_of_nonneg_right hc₂ (sq_nonneg b))

end Glass
