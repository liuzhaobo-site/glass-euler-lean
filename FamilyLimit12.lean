import FamilyCompact12
import OffsetCont12
open Real Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section
namespace Glass.TrainMesh12
open New12 Launch12 Initial12
variable {γ ε D C B L R Z J c b E : ℝ} {K : Set Point} {n : ℕ}
  {w : Fin n → ℝ} {f : Profile}

/-- Limits of parameter sequences have the expected full initial data and
remain admissible. Uniqueness within the actual solution class is a
separate mathematical obligation. -/
theorem family_sequential_limit (p : TrainFamily γ ε D C B L R Z J c b K n w f)
    (hg : 1 < γ) (hk : IsCompact K) (hb : 0 < b) (hb' : b ≤ 1) (hE : 0 < E)
    (hphys : closedBall (reference γ) (E*b) ⊆ {u | Physical γ u})
    (hBudget : ∀ a, Budget 6 8 (reference γ) (E*b) (p.W a))
    (hLip : ∀ a, LipBound 6 8 (E*b) (p.W a))
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i ≤ b)
    {a : ↥(offsets n)} {aSeq : ℕ → ↥(offsets n)} (ha : Tendsto aSeq atTop (𝓝 a)) :
    ∃ (U : Path) (k : ℕ → ℕ), StrictMono k ∧ Admissible γ 6 8 U ∧
      Budget 6 8 (reference γ) (E*b) U ∧ LipBound 6 8 (E*b) U ∧
      SliceEq 6 (U 0) (fun x => New12.train γ b w a.val f (x-3)) ∧
      ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 8, l1 6 (p.W (aSeq (k j)) t) (U t) < ζ := by
  obtain ⟨U,k,hk',hB,hL,hlim⟩ := budget_compact (by norm_num : (0:ℝ) < 6)
    (mul_pos hE hb) (fun j => hBudget (aSeq j)) (fun j => hLip (aSeq j))
  have hρ : 0 ≤ E*b := by positivity
  have hmem {V : Path} (h : Budget 6 8 (reference γ) (E*b) V) (t : ℝ) (ht : t ∈ Icc 0 8) :
      ∀ᵐ x ∂dx 6, V t x ∈ closedBall (reference γ) (E*b) := by
    filter_upwards [near_ae hρ (h.2 t ht)] with x hx
    rw [mem_closedBall,dist_eq_norm]; exact hx
  have hlim' (t : ℝ) (ht : t ∈ Icc 0 8) :
      Tendsto (fun j => l1 6 (p.W (aSeq (k j)) t) (U t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [hlim e he] with j hj
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
    exact hj t ht
  obtain ⟨W,hW,hEq⟩ := admissible_closed hg (by norm_num) (by norm_num)
    (isCompact_closedBall _ _) hphys (fun j => p.admissible (aSeq (k j)))
    (fun j => hmem (hBudget (aSeq (k j)))) (fun j => p.integrable (aSeq (k j)))
    (hmem hB) hB.1 hlim'
  have h0 : (0:ℝ) ∈ Icc 0 8 := by norm_num
  have hinit := p.initial_full hg hk a
  have hinit' (j : ℕ) := p.initial_full hg hk (aSeq (k j))
  obtain ⟨Q,hQ,offset⟩ := train_offset_norm γ
  have hz : Tendsto (fun j => ‖(aSeq (k j)).val - a.val‖) atTop (𝓝 0) := by
    have h := (continuous_subtype_val.continuousAt.tendsto (x := a)).comp (ha.comp hk'.tendsto_atTop)
    simpa using (h.sub (tendsto_const_nhds (x := a.val))).norm
  have hdata : Tendsto (fun j => l1 6 (p.W (aSeq (k j)) 0) (p.W a 0)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => l1_nonneg _ _ _) _ (by simpa using hz.const_mul (Q*b))
    intro j
    rw [l1_of_eq (hinit' j) hinit]
    exact offset (z := (aSeq (k j)).val) (z' := a.val) hb.le hb' hw hs
  have he : SliceEq 6 (U 0) (p.W a 0) := by
    apply l1_zero_eq (hB.1 0 h0).1 (p.integrable a 0 h0).1
    have h := l1_tendsto (fun j => (p.integrable (aSeq (k j)) 0 h0).1)
      (fun j => (p.integrable (aSeq (k j)) 0 h0).1) (hB.1 0 h0).1 (p.integrable a 0 h0).1
      (hlim' 0 h0) hdata
    exact tendsto_nhds_unique h (by simp [l1])
  have hBW : Budget 6 8 (reference γ) (E*b) W := by
    refine ⟨?_,fun t ht => near_slice_eq (hB.2 t ht) (hEq t ht).symm⟩
    intro t ht
    refine ⟨(near_slice_eq (hB.2 t ht) (hEq t ht).symm).1,?_⟩
    have h₁ := (hB.1 t ht).2
    apply h₁.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact l1_of_eq (hEq s hs).symm (hEq t ht).symm
  refine ⟨W,k,hk',hW,hBW,?_,(hEq 0 h0).trans (he.trans hinit),?_⟩
  · intro s hs t ht
    rw [l1_of_eq (hEq t ht) (hEq s hs)]
    exact hL s hs t ht
  intro ζ hζ
  filter_upwards [hlim ζ hζ] with j hj t ht
  rw [l1_of_eq EventuallyEq.rfl (hEq t ht)]
  exact hj t ht
end Glass.TrainMesh12

