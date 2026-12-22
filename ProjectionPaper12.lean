import IncidentStrip12

/-! Exact bounds before projection in §6. All constants used below are independent of both grids,
the strengths, and the number of trains. We retain the variation term before absorbing it. -/
open MeasureTheory Real Filter Set Finset Metric
open scoped ENNReal Topology
noncomputable section
namespace Glass.IncidentStrip12
open New12 New12.Trains

/-- (6.3) on the very same middle samples used in the joint map. -/
theorem inverse_uniform {γ : ℝ} (hg : 1 < γ) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧
    ∀ {n : ℕ} {b c : ℝ} {f : Profile}, 0 < n → 0 < b → b ≤ 1/4 → 0 < c → c ≤ ε →
    Near 1 (reference γ) (c*b) f →
    (∀ i, acousticC γ (pairs n γ f i).1 (ent n γ f i) * chi γ (strength n γ b f i) = chi γ b ∧
      |strength n γ b f i - b| ≤ A*c*b ∧
      S n γ b f i = ent n γ f i + jump γ (strength n γ b f i) ∧
      ∀ d, acousticC γ (pairs n γ f i).1 (ent n γ f i) * chi γ d = chi γ b →
        d = strength n γ b f i) ∧
    ‖adjacent (S n γ b f) - adjacent (ent n γ f)‖ ≤
      32*shockCoeff γ*b^2*traceSize (pairs n γ f) (ent n γ f) := by
  obtain ⟨δ,B,hδ,hB,test⟩ := speed_test hg
  refine ⟨min δ (1/(16*B)),8*B,by positivity,by positivity,?_⟩
  intro n b c f hn hb hu hc hε hf
  obtain ⟨hle,hsmall⟩ := le_min_iff.mp hε
  have hcut : c*b ≤ δ :=
    (mul_le_of_le_one_right hc.le (by linarith only [hu])).trans hle
  have speed (i) : |log (acousticC γ (pairs n γ f i).1 (ent n γ f i))| ≤ 2*B*(c*b) :=
    (test hn (mul_pos hc hb) hcut hf i).2
  have band (i) : |log (acousticC γ (pairs n γ f i).1 (ent n γ f i))| ≤ b/8 := by
    refine (speed i).trans ?_
    linarith only [mul_le_mul_of_nonneg_right
      ((le_div_iff₀' (show 0 < 16*B by positivity)).mp hsmall) hb.le]
  refine ⟨?_,correction hg hb hu band⟩
  intro i
  obtain ⟨_,he,hd⟩ := drive_spec hg hb (band i)
  obtain ⟨d,_,_,_,_,uniq⟩ := incident_strength hg hb (band i)
  refine ⟨he,hd.trans ?_,rfl,fun e h => (uniq e h).trans (uniq _ he).symm⟩
  linarith only [speed i]

end Glass.IncidentStrip12

namespace Glass.New12.Trains

variable {γ b c C D R : ℝ} {n j : ℕ} {a : Strengths n}
    {u : Fin (n+1) → ℝ × ℝ} {s : CellMeans n}

/-- The unprojected step is exactly the rescaled residual, including its sign. -/
theorem step_residual (hg : 1 < γ) (hj : 0 < j) (hb : 0 < b) (a : Strengths n)
    (star out : CellMeans n) :
    (j * deriv (jump γ) b) • beforeProjection γ b j a star out =
      -(adjacent out - adjacent star - (j * deriv (jump γ) b) • a) := by
  have hp := mul_pos (show 0 < (j:ℝ) by exact_mod_cast hj) (jump_deriv_pos hg hb.ne')
  unfold beforeProjection
  rw [smul_add,smul_inv_smul₀ hp.ne']
  abel

/-- (6.7), with the full signed residual before the strength component is fixed.
The input on the reverse side is just its actual terminal variation bound. -/
theorem Forward.paper_projection (hn : 0 < n) (hj : 0 < j) (hg : 1 < γ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hs : C*√c ≤ 1/2)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1/4) (hcut : D*(c*b) ≤ 1)
    (ha : ‖a‖ ≤ √c*b) (hf : Forward γ C D c b j a u s)
    (hχ : ∀ i, |log (acousticC γ (u i).1 (s i))| ≤ b/8)
    (hR : errorFactor γ C D ≤ R) {g : ℝ → ℝ}
    (hgvar : eVariationOn g univ ≤ ENNReal.ofReal (R*b^6)) :
    let out := output γ b u s
    let star := midSamples n g
    let err := ‖adjacent out - adjacent star - (j * deriv (jump γ) b) • a‖
    err ≤ R * (3*c*j*b^3 + b^6 + b^2*traceSize u s) ∧
    err ≤ R * (4+totalFactor γ C D) * c*j*b^3 ∧
    ‖beforeProjection γ b j a star out‖ ≤
      (4*R*(4+totalFactor γ C D)/shockCoeff γ) * c*b := by
  let out := output γ b u s
  let star := midSamples n g
  let t := totalFactor γ C D
  have hκ := shockCoeff_pos hg
  have hpass : 0 ≤ passFactor D := by unfold passFactor; positivity
  have hR' := (max_le_iff.mp hR).2
  have hR₀ : 0 ≤ R := by linarith only [hpass,hκ,hR']
  have hc₀ := hb.le.trans hbc
  obtain ⟨_,ht,p,m,hp,hm,he⟩ := hf.estimates hn hj hg hC hD hs hb hbc hc hcut ha
  have hstar : ‖adjacent star‖ ≤ R*b^6 := by
    rw [PiLp.norm_eq_of_L1]
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ R*b^6)).mp
    refine (variation_means hn g).trans ?_
    exact iInf_le_of_le ⟨g,Filter.EventuallyEq.rfl⟩
      ((eVariationOn.mono g (subset_univ (Ioo 0 1))).trans hgvar)
  let P := fun i => Fixed12.signed (p i) (m i)
  let k := (j:ℝ) * deriv (jump γ) b
  have htrain : ‖(∑ i, P i) - k • a‖ ≤ j * (2*R*c*b^3) := by
    have hpulse (i) : ‖P i - deriv (jump γ) b • a‖ ≤ 2*R*c*b^3 := by
      refine (Fixed12.pair_error (hp i) (hm i)).trans ?_
      rw [← mul_assoc,← mul_assoc]
      have := (max_le_iff.mp hR).1
      gcongr
    have h := (norm_sum_le univ (fun i => P i - deriv (jump γ) b • a)).trans
      (sum_le_sum (s := univ) fun i _ => hpulse i)
    simpa only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      k,mul_smul,Nat.cast_smul_eq_nsmul] using h
  have htrace : 0 ≤ traceSize u s := by unfold traceSize; positivity
  have hfull : ‖adjacent out - adjacent star - k • a‖ ≤
      R*(3*c*j*b^3 + b^6 + b^2*traceSize u s) := by
    have hfinal : ‖adjacent out - adjacent s‖ ≤ 32*shockCoeff γ*b^2*traceSize u s :=
      correction hg hb (hbc.trans hc) hχ
    rw [show adjacent out - adjacent star - k • a =
      (adjacent out - adjacent s) + (adjacent s - ∑ i, P i) +
       ((∑ i, P i) - k • a) - adjacent star by abel]
    refine (norm_sub_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hfinal he))
        htrain)) hstar).trans ?_)
    have hp' : passFactor D ≤ R := by linarith only [hκ,hR']
    have hκ' : 32*shockCoeff γ ≤ R := by linarith only [hpass,hR']
    calc
      _ ≤ R*b^2*traceSize u s + R*c*j*b^3 + j*(2*R*c*b^3) + R*b^6 := by gcongr
      _ = _ := by ring
  have hbound : ‖adjacent out - adjacent star - k • a‖ ≤ R * (4+t)*c*j*b^3 := by
    have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
    have hb' : b ≤ 1 := by linarith only [hbc,hc]
    have h₁ : b^2 ≤ c := (pow_le_of_le_one hb.le hb' (by decide : 2 ≠ 0)).trans hbc
    have h₂ : b^3 ≤ c*j := ((pow_le_of_le_one hb.le hb' (by decide : 3 ≠ 0)).trans
      hbc).trans (le_mul_of_one_le_right hc₀ hj')
    have h₃ : b^6 ≤ c*j*b^3 := by rw [show b^6 = b^3*b^3 by ring]; gcongr
    have h₄ := mul_le_mul h₁ ht htrace hc₀
    refine hfull.trans ?_
    calc
      _ ≤ R*(3*c*j*b^3 + c*j*b^3 + c*(t*j*b^3)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h₃) h₄) hR₀
      _ = _ := by ring
  refine ⟨hfull,hbound,?_⟩
  have hj₀ : 0 < (j:ℝ) := by exact_mod_cast hj
  have hk : 0 < k := mul_pos hj₀ (jump_deriv_pos hg hb.ne')
  have hk' := mul_le_mul_of_nonneg_left
    (jump_deriv_bounds hg hb.le (show b ≤ 1/2 by linarith only [hbc,hc])).1 hj₀.le
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)*(shockCoeff γ/4*b^2) by positivity)
  calc
    _ ≤ k * ‖beforeProjection γ b j a star out‖ :=
      mul_le_mul_of_nonneg_right hk' (norm_nonneg _)
    _ = ‖adjacent out - adjacent star - k • a‖ := by
      rw [← Real.norm_of_nonneg hk.le,← norm_smul,Real.norm_of_nonneg hk.le]
      unfold k
      rw [step_residual hg hj hb,norm_neg]
    _ ≤ R * (4+t) * c*j*b^3 := hbound
    _ = _ := by unfold t; field_simp

end Glass.New12.Trains

