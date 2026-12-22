import Next.ClassicalRegion
import Next.GapAutomatic

/-! §6.2. Bounds for the transmitted acoustic pair and for the oscillation
behind the shock, uniform over the grid and the particular smooth solution. -/
open Set Real
open scoped NNReal
namespace Glass.ForwardGrid

variable {γ : ℝ}

private theorem exp_box {K : ℝ≥0}
    (hK : LipschitzOnWith K exp (Icc (-4) 4)) {q Q : ℝ}
    (hq : |q| ≤ 4) (hQ : |Q| ≤ 4) :
    |exp q - exp Q| ≤ K * |q-Q| := by
  simpa only [Real.dist_eq] using hK.dist_le_mul q (abs_le.mp hq) Q (abs_le.mp hQ)

private theorem transmitted_box (hg : 1 < γ) {b q v S : ℝ} {K : ℝ≥0}
    (hK : LipschitzOnWith K exp (Icc (-4) 4))
    (hb : 0 < b) (hb' : b ≤ 1) (hq : |q| ≤ b) (hv : |v| ≤ b)
    (hd : fixedStrength hg b q S ∈ Icc (b/2) (2*b)) :
    |fixedLogP hg b q S| ≤ 3*b ∧
      |fixedLogP hg b q S| + |fixedVelocity hg b q v S| ≤ (4+2*(K:ℝ))*b := by
  have hdiff : |fixedLogP hg b q S - q| ≤ 2*b := by
    rw [fixedLogP,add_sub_cancel_left,abs_of_nonneg ((half_pos hb).le.trans hd.1)]
    exact hd.2
  have hQ : |fixedLogP hg b q S| ≤ 3*b := by
    have := abs_sub_le (fixedLogP hg b q S) q 0
    rw [sub_zero,sub_zero] at this
    linarith only [this,hdiff,hq]
  have he := (exp_box hK (q := fixedLogP hg b q S) (Q := q)
    (by linarith only [hQ,hb']) (by linarith only [hq,hb'])).trans
    (mul_le_mul_of_nonneg_left hdiff K.coe_nonneg)
  have hχ : 1 ≤ chi γ b := by
    simpa only [one_mul] using (div_le_iff₀ (chi_pos hg b)).mp (inv_chi_le hg hb)
  have hv' : |fixedVelocity hg b q v S| ≤ b + K * (2*b) := by
    unfold fixedVelocity
    refine (abs_sub _ _).trans (add_le_add hv ?_)
    rw [abs_div,abs_of_pos (chi_pos hg b)]
    exact (div_le_self (abs_nonneg _) hχ).trans he
  exact ⟨hQ,by linarith only [hQ,hv']⟩

private theorem log_gap_box (hg : 1 < γ) {q Q S m A : ℝ} (hm : 0 < m) (hA : 0 ≤ A)
    (hm' : m+A ≤ zGap γ Q S) (he : |zGap γ q S - zGap γ Q S| ≤ A) :
    |q-Q| ≤ 2*A / (alpha γ*m) := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have h₁ := Tilt.gap_pressure (q := Q) (Q := q) (S := S) hg hm hA
    (by linarith only [hm',hA]) (by linarith only [hu,hA])
  have h₂ := Tilt.gap_pressure (q := q) (Q := Q) (S := S) hg hm hA
    (by linarith only [hm',hl]) (by linarith only [hl,hA])
  exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩

set_option maxHeartbeats 550000 in
theorem behind_size (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η L : ℝ, 0 < δ ∧ 0 < η ∧ 0 < L ∧ ∀ {n j : ℕ} {b c D : ℝ}
      {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 2*c ≤ beta γ/160 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2 * (R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let d := 1/chi γ b
    let r := (1-b/64)/chi γ b
    ∀ {q v : Tilt.Plane → ℝ},
    (∀ x, (q (4+d*(1-x),x),v (4+d*(1-x),x)) = outgoingPair hg (a.param x)) →
    (∀ p ∈ Tilt.strip 1 1 4 12 d r, Tilt.SmoothAt γ q v (fun x => a.S x-a.z) p) →
    ∃ Q V : ℝ, |Q| + |V| ≤ L*b ∧ ∀ p ∈ Tilt.strip 1 1 4 8 d r,
      |q (p.2,p.1)-Q| + |v (p.2,p.1)-V| + |exp (q (p.2,p.1))-exp Q| ≤ L*b^6 := by
  obtain ⟨δ,η,hδ,hη,hbe⟩ := behind_from_data hg hC hr
  obtain ⟨δ',hδ',hnear⟩ := strength_near hg
  let M := 1+δ+|entropy γ (reference γ)|+jump γ 1
  obtain ⟨A,m,hA,hm,hrect⟩ := initial_rectangle hg M C R hC hr
  obtain ⟨η',hη',hsmall,hbox⟩ := rectangle_small hg hA hm
  obtain ⟨K,hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by decide) (convex_Icc (-4) 4) isCompact_Icc
  let B := 2*A / (alpha γ*(m/2))
  have hB : 0 < B := div_pos (by positivity) (mul_pos (alpha_bounds hg).1 (half_pos hm))
  refine ⟨min δ (min δ' 1),min η η',max (4+2*(K:ℝ)) (B+A+K*B),
    by positivity,by positivity,by positivity,?_⟩
  intro n j b c D G a h he hn hc hc' _hc₀ hb hb' hu hs d r q v ht hsol
  obtain ⟨hb₀,hb₁⟩ := le_min_iff.mp hb'
  have hb₂ := hb₁.trans hsmall
  have hb₃ : b ≤ 1 := by linarith only [hb₂]
  simp only [min_mul_of_nonneg _ _ hb.le,le_min_iff,one_mul] at hu hs
  obtain ⟨hr',hrd,hbehind⟩ := hbe h he hn hc hc' hb hb₀ hu.1 hs.1 ht hsol
  have hM := h.param_bound he hg hn hr hb hb₃ hδ hu.1 hs.1
  have hrec := hrect h he hc hc' hb hb₃ hM
  obtain ⟨h₁,h₂⟩ := hbox b hb hb₁
  let U := outgoingPair hg (a.param 0)
  have hv₀ : |(middleInterp (G.u a.x) 0).2| ≤ b := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le _).trans ((he.trace_bound a 0).trans hu.2.2)
  obtain ⟨hq₀,hs₀⟩ := h.bounds he hn hr 0
  have hd := (hnear hb hb₂ (hq₀.trans hu.2.1) (hs₀.trans hs.2.1)).2
  obtain ⟨hQ,hQV⟩ : |U.1| ≤ 3*b ∧ |U.1|+|U.2| ≤ (4+2*(K:ℝ))*b :=
    transmitted_box hg hK hb hb₃ (hq₀.trans hu.2.2) hv₀ hd
  refine ⟨U.1,U.2,hQV.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le),?_⟩
  let S := fun x => a.S x-a.z
  have ha : Antitone S := fun _ _ hxy => sub_le_sub (h.2.2.1 hxy) le_rfl
  have hdev : ∀ i, ∀ p ∈ Tilt.strip 1 1 4 8 d r,
      |Tilt.deviation γ U.1 U.2 q v S i p| ≤ A*b^6 := by
    refine Tilt.deviation_bound hg hr' hrd ha ?_ ?_
    · intro p hp
      have hp' := hbehind.strip hrd p.1 hp.1 p.2 hp.2
      exact ⟨hp'.1.1,hp'.2⟩
    · intro i p _ hΓ
      have ht' := ht p.1
      rw [show 4+d*(1-p.1) = p.2 by linarith only [hΓ]] at ht'
      unfold Tilt.deviation
      rw [show q (p.2,p.1) = _ from congrArg Prod.fst ht',
        show v (p.2,p.1) = _ from congrArg Prod.snd ht']
      exact (hrec p.1 0).2 i
  intro p hp
  obtain ⟨hv,hgap⟩ := Tilt.gap_deviation hg (fun i => hdev i p hp)
  have hx := log_gap_box hg (half_pos hm) (by positivity : 0 ≤ A*b^6)
    (h₁.trans (hrec p.1 0).1) hgap
  have hx' : |q (p.2,p.1)-U.1| ≤ B*b^6 := hx.trans_eq (by unfold B; ring)
  have hq : |q (p.2,p.1)| ≤ 4 := by
    have hdist := abs_sub_le (q (p.2,p.1)) U.1 0
    rw [sub_zero,sub_zero] at hdist
    linarith only [hdist,hQ,hx.trans h₂,hb₃]
  have hE := (exp_box hK hq (show |U.1| ≤ 4 by linarith only [hQ,hb₃])).trans
    (mul_le_mul_of_nonneg_left hx' K.coe_nonneg)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity : 0 ≤ b^6))
  exact (add_le_add (add_le_add hx' hv) hE).trans_eq (by ring)

end Glass.ForwardGrid
