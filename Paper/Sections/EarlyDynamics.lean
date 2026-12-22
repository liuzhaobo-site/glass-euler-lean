import Paper.Sections.EarlyCost

/-! §8.5. Spatial integration of the estimate before the first principal
support arrives. The finite density bound may depend on the trial. -/
open Set MeasureTheory Filter
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H h B A : ℝ}

theorem TrialBand.label_bound {j : SpeedBand} (F : TrialBand ι j H) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 H, ∀ x, (∑ l, F.labelDensity t x l) ≤ A := by
  choose M hM using fun l => isCompact_Icc.exists_bound_of_continuousOn (F.cont l)
  choose L hL using fun l => (F.compact l).exists_bound_of_continuous (F.shape l)
  refine ⟨∑ l, |M l| * |L l|, Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
  intro t ht x
  refine Finset.sum_le_sum fun l _ => ?_
  have hm : F.m l t ≤ |M l| :=
    (le_abs_self _).trans ((hM l t ht).trans (le_abs_self _))
  have hp : F.φ l (x-F.X l t) ≤ |L l| :=
    (le_abs_self _).trans ((hL l _).trans (le_abs_self _))
  exact mul_le_mul hm hp (F.nonneg _ _) (abs_nonneg _)

theorem common_label_bound (a : TrialBand ι .a H) (d : TrialBand κ .d H) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ t ∈ Icc 0 H, ∀ x, (∑ l, a.labelDensity t x l) ≤ A) ∧
      ∀ t ∈ Icc 0 H, ∀ x, (∑ i, d.labelDensity t x i) ≤ A := by
  obtain ⟨u,hu,ha⟩ := a.label_bound
  obtain ⟨v,_,hd⟩ := d.label_bound
  exact ⟨max u v,hu.trans (le_max_left _ _),
    fun t ht x => (ha t ht x).trans (le_max_left _ _),
    fun t ht x => (hd t ht x).trans (le_max_right _ _)⟩

variable {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem BookTrial.early_rate (ht : BookTrial a d k P h B)
    (hh : 0 < h) (hB : 0 ≤ B) (O : Finset κ) (hA : 0 ≤ A)
    (ha : ∀ t ∈ Icc 0 H, ∀ x, (∑ l, a.labelDensity t x l) ≤ A)
    (hd : ∀ t ∈ Icc 0 H, ∀ x, (∑ i, d.labelDensity t x i) ≤ A)
    (T : ℝ) (hT : T ≤ H)
    (hz : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ x,
      (∀ i ∉ O, d.labelDensity s x i = 0) ∨ (∀ n, (P s x).rate n = 0)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      (∑ i ∈ O, spaceRate P (ld i) s) + (∑ r, spaceRate P (lk r) s) ≤
        2*spendCoeff h B * A * ((∑ i ∈ O, d.m i s) + ∑ r, k.m r s) := by
  have hs : Icc 0 T ⊆ Icc 0 H := Icc_subset_Icc_right hT
  have hi : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ n, Integrable (fun x => (P s x).rate n) :=
    ae_all_iff.mpr fun n => (ht.rate n).prod_right_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,hz,ae_restrict_of_ae_restrict_of_subset hs hi,
    ae_restrict_of_ae_restrict_of_subset hs ht.rows] with s ht' hz' hi' hr
  have hm := hs ht'
  have hr₁ := integrable_finsetSum O (fun i _ => hi' (ld i))
  have hr₂ := integrable_finsetSum Finset.univ (fun r _ => hi' (lk r))
  have hd₁ := integrable_finsetSum O (fun i _ => (d.label_spec hm i).2.2)
  have hd₂ := integrable_finsetSum Finset.univ (fun r _ => (k.label_spec hm r).2.2)
  have he := integral_mono_ae (hr₁.add hr₂) ((hd₁.add hd₂).const_mul (2*spendCoeff h B*A)) (by
    filter_upwards [hr,hz'] with x hx hz''
    obtain ⟨_,_,_,_,hc⟩ := hx
    rcases hz'' with ho|ho
    · exact hc.early_cost hh hB (a.density_pos hm x) (d.density_pos hm x) (k.density_pos hm x)
        O ho hA (ha s hm x) (hd s hm x)
    · have hn : 0 ≤ 2*spendCoeff h B*A := by unfold spendCoeff; positivity
      simp only [Pi.add_apply,ho,Finset.sum_const_zero,zero_add]
      exact mul_nonneg hn (add_nonneg (Finset.sum_nonneg fun i _ => d.density_pos hm x i)
        (Finset.sum_nonneg fun r _ => k.density_pos hm x r)))
  rw [integral_add' hr₁ hr₂,integral_const_mul,integral_add' hd₁ hd₂,
    integral_finsetSum O (fun i _ => hi' (ld i)),
    integral_finsetSum _ (fun r _ => hi' (lk r)),
    integral_finsetSum O (fun i _ => (d.label_spec hm i).2.2),
    integral_finsetSum _ (fun r _ => (k.label_spec hm r).2.2)] at he
  simp only [d.label_mass,k.label_mass] at he
  exact he

end Glass
