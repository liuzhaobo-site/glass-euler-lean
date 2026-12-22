import Paper.Sections.TotalBirth

/-! §8.3. A label's fraction of the launch weights bounds the same
fraction of the total credits in its launch step. Only the credits,
not the amplified masses, are summed in the step budgets. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Classical
namespace Glass
variable {ι κ ν σ : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype σ]
    {H h B V C K w : ℝ}

theorem CrossingBook.Rules.birth_fraction {P : CrossingBook ι κ ν}
    {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ}
    {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    (hr : P.Rules h B a d k M Tad Tak Tkd)
    (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r)
    {i : κ} {s : Finset κ} {D : ℝ} (hw : P.w i ≤ D * ∑ j ∈ s, P.w j) :
    P.birth i ≤ D * ∑ j ∈ s, P.birth j := by
  have hn : 0 ≤ ∑ j, P.birth j := Finset.sum_nonneg fun j _ => hr.birth_nonneg ha hd hk j
  unfold CrossingBook.birth at hn ⊢
  rw [← Finset.sum_mul,hr.weight.2,one_mul] at hn
  rw [← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw hn

variable {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem BookTrial.credit_fraction (ht : BookTrial a d k P h B)
    {i : κ} {s : Finset κ} {D : ℝ}
    (hw : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
      (P t x).w i ≤ D * ∑ j ∈ s, (P t x).w j) :
    (∫ t in Icc 0 H, credit P H i t) ≤ D * ∑ j ∈ s, ∫ t in Icc 0 H, credit P H j t := by
  have hi (j : κ) (_ : j ∈ s) := (ht.credit_integrable j).integrable
  rw [← integral_finsetSum _ hi,← integral_const_mul]
  refine integral_mono_ae (ht.credit_integrable i) ((integrable_finsetSum _ hi).const_mul D) ?_
  have hsp : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ j, Integrable (fun x => (P t x).birth j) :=
    ae_all_iff.mpr fun j => (ht.birth_integrable j).prod_right_ae
  filter_upwards [ht.rows,hw,hsp,ae_restrict_mem measurableSet_Icc] with t hr hm hi' hmem
  have he (j : κ) : credit P H j t = ∫ x, (P t x).birth j := by
    rw [credit,indicator_of_mem hmem]
  simp only [he]
  rw [← integral_finsetSum _ (fun j _ => hi' j),← integral_const_mul]
  refine integral_mono_ae (hi' i) ((integrable_finsetSum _ (fun j _ => hi' j)).const_mul D) ?_
  filter_upwards [hr,hm] with x hx hw'
  obtain ⟨_,_,_,_,hrule⟩ := hx
  exact hrule.birth_fraction (a.density_pos hmem x) (d.density_pos hmem x)
    (k.density_pos hmem x) hw'

theorem BookTrial.ordinary_credit_bound (ht : BookTrial a d k P h B)
    (hs : TotalStrength a d k P C K V) {i : κ} (hz : d.m i 0 = 0)
    {t : ℝ} (hmem : t ∈ Icc 0 H) :
    d.m i t ≤ exp (K*V) * ∫ s in Icc 0 H, credit P H i s := by
  obtain ⟨he,hfac⟩ := hs.ordinary i 0 t le_rfl hmem.1 hmem.2
  rw [hz,mul_zero,zero_add,intervalIntegral.integral_of_le hmem.1,
    ← integral_Icc_eq_integral_Ioc] at he
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 H := Icc_subset_Icc_right hmem.2
  have hn := ae_restrict_of_ae_restrict_of_subset hsub (ht.credit_nonneg i)
  have hi := ht.credit_integrable i
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_mono_set hi (ht.credit_nonneg i)
    (Eventually.of_forall fun _ h => hsub h)) (exp_pos (K*V)).le)
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg _ ((hi.mono_set hsub).integrable.const_mul _)
  · filter_upwards [hn,ae_restrict_mem measurableSet_Icc] with s hs' hm
    exact mul_le_mul_of_nonneg_right (hfac s hm).2 hs'
  · filter_upwards [hn] with s hs'
    exact mul_nonneg (exp_pos _).le hs'

theorem BookTrial.ordinary_share (ht : BookTrial a d k P h B)
    (hs : TotalStrength a d k P C K V) (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B)
    (O : Finset κ) (g : κ → σ) (hz : ∀ i ∈ O, d.m i 0 = 0)
    (hw : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ i ∈ O,
      (P s x).w i ≤ 4*√w*(∑ j with g j = g i, (P s x).w j)) :
    ∃ b : σ → ℝ, (∀ j, 0 ≤ b j) ∧ (∑ j, b j) ≤ 24*(2*B/h)*V^2 ∧
      ∀ t ∈ Icc 0 H, ∀ i ∈ O, d.m i t ≤ (4*exp (K*V))*√w*b (g i) := by
  let b := fun r => ∑ j with g j = r, ∫ s in Icc 0 H, credit P H j s
  refine ⟨b,fun _ => Finset.sum_nonneg (fun j _ => integral_nonneg_of_ae (ht.credit_nonneg j)),
    ?_,?_⟩
  · exact (Finset.sum_fiberwise Finset.univ g
      (fun i => ∫ s in Icc 0 H, credit P H i s)).trans_le (ht.totalBirth hs.bands hH hh hB)
  intro t hmem i hi
  have hu : (∫ s in Icc 0 H, credit P H i s) ≤ 4*√w*b (g i) := by
    apply ht.credit_fraction (s := Finset.univ.filter fun j => g j = g i)
    filter_upwards [hw] with s h
    filter_upwards [h] with x hx
    exact hx i hi
  exact (ht.ordinary_credit_bound hs (hz i hi) hmem).trans
    ((mul_le_mul_of_nonneg_left hu (exp_pos (K*V)).le).trans_eq (by ring))

end Glass
