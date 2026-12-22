import Next.ClassicalRegion

open Real Set
namespace Glass

private theorem pair_variation_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : ℝ → X) (g : ℝ → Y) (I : Set ℝ) :
    eVariationOn (fun x => (f x,g x)) I ≤ eVariationOn f I + eVariationOn g I := by
  apply iSup_le
  rintro ⟨n,⟨w,hw,hm⟩⟩
  refine le_trans ?_ (add_le_add (eVariationOn.sum_le (f := f) (n := n) hw hm)
    (eVariationOn.sum_le (f := g) (n := n) hw hm))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Prod.edist_eq]
  exact max_le le_self_add le_add_self

/-- Uniform transfer of pressure, velocity and entropy variation to
conserved variables on a bounded set of logarithmic coordinates. -/
theorem gas_variation (γ A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q v S : ℝ → ℝ) (I : Set ℝ) (P V E : ℝ),
      0 ≤ P → 0 ≤ V → 0 ≤ E →
      (∀ x ∈ I, |q x| ≤ A ∧ |v x| ≤ A ∧ |S x| ≤ A) →
      eVariationOn (fun x => exp (q x)) I ≤ ENNReal.ofReal P →
      eVariationOn v I ≤ ENNReal.ofReal V →
      eVariationOn S I ≤ ENNReal.ofReal E →
      eVariationOn (fun x => gasState γ (q x) (v x) (S x)) I ≤ ENNReal.ofReal (K*(P+V+E)) := by
  let B := (Icc (exp (-A)) (exp A) ×ˢ Icc (-A) A) ×ˢ Icc (-A) A
  let F := fun z : (ℝ × ℝ) × ℝ => gasState γ (log z.1.1) z.1.2 z.2
  have hF : ContDiffOn ℝ 1 F B := by
    intro z hz
    have hp : 0 < z.1.1 := (exp_pos _).trans_le hz.1.1.1
    have hq : ContDiffAt ℝ 1 (fun y : (ℝ × ℝ) × ℝ => log y.1.1) z :=
      contDiffAt_fst.fst.log hp.ne'
    have ht : ContDiffAt ℝ 1 (fun y : (ℝ × ℝ) × ℝ =>
        triple (gasTau γ (log y.1.1) y.2) y.1.2 (exp (log y.1.1))) z := by
      apply (contDiffAt_piLp _).mpr
      intro i
      fin_cases i
      · exact ((contDiffAt_snd.sub hq).div_const γ).exp
      · exact contDiffAt_fst.snd
      · exact hq.exp
    have hc : ContDiff ℝ 1 (conserved γ) := (conserved_smooth γ).of_le (by decide)
    exact (hc.contDiffAt.comp z ht).contDiffWithinAt
  obtain ⟨C,hC⟩ := hF.exists_lipschitzOnWith one_ne_zero
    (((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_Icc _ _))
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  let K := max (A+1) (C : ℝ)
  have hK : 0 < K := lt_max_of_lt_left (by positivity)
  refine ⟨K,hK,?_⟩
  intro q v S I P V E hP hV hE hb hp hv hs
  let p := fun x => exp (q x)
  let U := fun x => ((p x,v x),S x)
  have hU : MapsTo U I B := by
    intro x hx
    obtain ⟨hq,hv',hs'⟩ := hb x hx
    obtain ⟨h₁,h₂⟩ := abs_le.mp hq
    exact ⟨⟨⟨exp_le_exp.mpr h₁,exp_le_exp.mpr h₂⟩,abs_le.mp hv'⟩,abs_le.mp hs'⟩
  have hu : eVariationOn U I ≤ ENNReal.ofReal (P+V+E) := by
    rw [ENNReal.ofReal_add (add_nonneg hP hV) hE,ENNReal.ofReal_add hP hV]
    exact (pair_variation_le (fun x => (p x,v x)) S I).trans
      (add_le_add ((pair_variation_le p v I).trans (add_le_add hp hv)) hs)
  have heq : (fun x => gasState γ (q x) (v x) (S x)) = F ∘ U := by
    funext x
    simp only [Function.comp_apply,F,U,p,log_exp]
  rw [heq,ENNReal.ofReal_mul hK.le]
  refine (hC.comp_eVariationOn_le hU).trans (mul_le_mul' ?_ hu)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

end Glass
