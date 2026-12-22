import Next.RestartSafe

noncomputable section
open Real Set
open scoped ContDiff
namespace Glass.Tilt

def chartInv (γ : ℝ) (g : State → State) (i : Bool) (y : State) :=
  zInvariant γ (orientation i) (log (pressure γ (g y))) (g y 1) (entropy γ (g y))

def chartArgs (γ : ℝ) (g : State → State) (i : Bool) (x : ℝ) (y : State) : Args :=
  (x,chartInv γ g i y,chartInv γ g (!i) y)

variable {γ d r x : ℝ} {S : ℝ → ℝ} {A : Set State}
  {g : State → State} {y : State}

theorem chartInv_reg (hg : 1 < γ) (hp : Physical γ (g y))
    (hd : ContDiffAt ℝ 1 g y) (i : Bool) : ContDiffAt ℝ 1 (chartInv γ g i) y := by
  have ho := (physical_open hg).mem_nhds hp
  have hs : ContDiffAt ℝ 1 (fun u => entropy γ (g u)) y :=
    ((entropy_smooth hg).contDiffAt ho |>.of_le (by decide)).comp y hd
  have hq : ContDiffAt ℝ 1 (fun u => log (pressure γ (g u))) y :=
    (((pressure_smooth γ).contDiffAt ho |>.of_le (by decide)).comp y hd).log hp.2.ne'
  have hv : ContDiffAt ℝ 1 (fun u => g u 1) y :=
    (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).contDiff.contDiffAt.comp y hd
  unfold chartInv
  simp only [zInvariant_eq hg,zGap,gasH]
  fun_prop

theorem chart_decode (hg : 1 < γ) (hp : Physical γ (g y))
    (hs : entropy γ (g y) = S x) :
    decode γ S (chartArgs γ g true x y) = g y := by
  have h := gap_inverse hg (log (pressure γ (g y))) (g y 1) (entropy γ (g y))
  simp only [decode,chartArgs,orderedQ,chartInv,orientation,Bool.not_true,
    Bool.false_eq_true,ite_true,ite_false,← hs,h.2.1,h.2.2]
  exact gasState_surj hg hp

theorem chart_safe (hg : 1 < γ) (hk : r < d) (hp : Physical γ (g y))
    (ha : g y ∈ A) (hs : entropy γ (g y) = S x)
    (hc : 1/EulerSound γ (g y) ≤ d-2*(d-r)) (i : Bool) :
    restartSafe γ d r S A i (chartArgs γ g i x y) := by
  obtain ⟨hl,hq,_⟩ := gap_inverse hg (log (pressure γ (g y))) (g y 1) (entropy γ (g y))
  rw [eulerSound_eq_acoustic hg hp] at hc
  have hpos := one_div_pos.mpr (acousticC_pos hg (log (pressure γ (g y))) (entropy γ (g y)))
  have hb : d-r ≤ slopeTime γ r S i (chartArgs γ g i x y) := by
    cases i <;> simp only [chartArgs,slopeTime,orderedQ,chartInv,orientation,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,← hs,hq,neg_div] <;>
      linarith only [hc,hpos]
  have ht := (sub_pos.mpr hk).trans_le hb
  refine ⟨⟨?_,ht⟩,?_,?_⟩
  · cases i <;> exact hl
  · exact (div_lt_div_iff₀ ht (sub_pos.mpr hk)).mpr (by linarith only [ht,hb])
  · rintro rfl
    rwa [chart_decode hg hp hs]

theorem strict_margin {c χ : ℝ} (hχ : 0 < χ) (hc : χ < c)
    (hd : d = 1/χ) (hm : (d-r)*(-c/(1+-c/χ)) < 1/2) :
    1/c < d - 2*(d-r) := by
  have hc' := hχ.trans hc
  have h : 0 < d-1/c := sub_pos.mpr (hd.symm ▸ one_div_lt_one_div_of_lt hχ hc)
  have hden : 1+-c/χ ≠ 0 := by
    rw [neg_div,← sub_eq_add_neg]
    exact sub_ne_zero.mpr (ne_of_lt ((one_lt_div hχ).mpr hc))
  have he : -c/(1+-c/χ) = 1/(d-1/c) := by
    apply (div_eq_div_iff hden h.ne').mpr
    rw [hd]
    field_simp
    ring
  rw [he,← mul_div_assoc,div_lt_iff₀ h] at hm
  linarith only [hm]

end Glass.Tilt

