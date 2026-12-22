import Update12
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! A closed convex compact factor of mass paths. The total bound is
on individual running maxima, not merely on simultaneous samples. -/
noncomputable section
open Set Metric Real
open scoped NNReal Classical
namespace Glass.Reverse12.Weighted.RateMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 95000

variable {H B : ℝ} {R : ℝ≥0} {ι : Type} [Fintype ι]

def scalarMass (H B : ℝ) (R : ℝ≥0) : Set C(Window H,ℝ) :=
  {f | (∀ t, f t ∈ Icc (0:ℝ) B) ∧ LipschitzWith R f}

def massBox (ι : Type) [Fintype ι] (H B : ℝ) (R : ℝ≥0) : Set (ι → C(Window H,ℝ)) :=
  {f | (∀ i, f i ∈ scalarMass H B R) ∧ ∀ t : ι → Window H, ∑ i, f i (t i) ≤ B}

theorem compact_scalar (H B : ℝ) (R : ℝ≥0) : IsCompact (scalarMass H B R) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have he : ContinuousMap.toFun '' scalarMass H B R =
        {f : Window H → ℝ | (∀ t, f t ∈ Icc (0:ℝ) B) ∧
          ∀ s t, dist (f s) (f t) ≤ (R:ℝ) * dist s t} := by
      ext f
      constructor
      · rintro ⟨f,⟨ha,hb⟩,rfl⟩
        exact ⟨ha,hb.dist_le_mul⟩
      rintro ⟨ha,hb⟩
      have h : LipschitzWith R f := LipschitzWith.of_dist_le_mul hb
      exact ⟨⟨f,h.continuous⟩,⟨ha,h⟩,rfl⟩
    rw [he,ofPred_and]
    refine (isCompact_pi_infinite fun _ => isCompact_Icc).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_le (by fun_prop) continuous_const
  apply UniformEquicontinuous.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  refine ⟨ε/((R:ℝ)+1),by positivity,?_⟩
  intro s t hst f
  apply (f.property.2.dist_le_mul s t).trans_lt
  have ht := (lt_div_iff₀ (by positivity : 0 < (R:ℝ)+1)).mp hst
  simpa only [mul_comm] using
    (mul_le_mul_of_nonneg_left (show (R:ℝ) ≤ R+1 from le_add_of_nonneg_right one_pos.le)
      (dist_nonneg (x := s) (y := t))).trans_lt ht

theorem compact_mass (ι : Type) [Fintype ι] (H B : ℝ) (R : ℝ≥0) :
    IsCompact (massBox ι H B R) := by
  unfold massBox
  rw [ofPred_and]
  refine (isCompact_pi_infinite fun _ => compact_scalar H B R).inter_right ?_
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro t
  exact isClosed_le (continuous_finsetSum _ fun i _ =>
    (continuous_eval_const (t i)).comp (continuous_apply i)) continuous_const

theorem convex_scalar (H B : ℝ) (R : ℝ≥0) : Convex ℝ (scalarMass H B R) := by
  intro f hf g hg a b ha hb he
  refine ⟨fun t => convex_Icc _ _ (hf.1 t) (hg.1 t) ha hb he,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (a * f s + b * g s) (a * f t + b * g t) ≤ _
  rw [Real.dist_eq,add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,← Real.dist_eq,← Real.dist_eq]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hf.2.dist_le_mul _ _) ha)
    (mul_le_mul_of_nonneg_left (hg.2.dist_le_mul _ _) hb)).trans_eq
      (by rw [← add_mul,he,one_mul])

theorem convex_mass (ι : Type) [Fintype ι] (H B : ℝ) (R : ℝ≥0) :
    Convex ℝ (massBox ι H B R) := by
  intro f hf g hg a b ha hb he
  refine ⟨fun i => convex_scalar H B R (hf.1 i) (hg.1 i) ha hb he,fun t => ?_⟩
  change (∑ i, (a * f i (t i) + b * g i (t i))) ≤ B
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hf.2 t) ha)
    (mul_le_mul_of_nonneg_left (hg.2 t) hb)).trans_eq (by rw [← add_mul,he,one_mul])

theorem zero_mass (ι : Type) [Fintype ι] (H : ℝ) (hB : 0 ≤ B) (R : ℝ≥0) :
    (0 : ι → C(Window H,ℝ)) ∈ massBox ι H B R :=
  ⟨fun _ => ⟨fun _ => ⟨le_rfl,hB⟩,(LipschitzWith.const _).weaken zero_le⟩,
    fun _ => by simpa using hB⟩


theorem read_running (hH : 0 ≤ H) {m : ι → C(Window H,ℝ)}
    (hm : m ∈ massBox ι H B R) {t : ℝ} (ht : t ∈ Icc 0 H) :
    (∑ i, runningMass (fun s => max (m i (projIcc 0 H hH s)) 0) t) ≤ B := by
  have h (i : ι) : ∃ x ∈ Icc (0:ℝ) t,
      runningMass (fun s => max (m i (projIcc 0 H hH s)) 0) t =
      max (m i (projIcc 0 H hH x)) 0 := by
    have hc := ((m i).continuous.comp (show Continuous (projIcc 0 H hH) from
      continuous_projIcc)).sup (continuous_const (y := (0:ℝ)))
    obtain ⟨x,hx,he,_⟩ := runningMass_attains
      (m := fun s => max (m i (projIcc 0 H hH s)) 0) hc.continuousOn ht
    exact ⟨x,hx,he⟩
  choose x _hx he using h
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (hm.2 (fun i => projIcc 0 H hH (x i)))
  intro i _
  rw [he i,max_eq_left ((hm.1 i).1 _).1]

theorem put_mass (hH : 0 ≤ H) {m : ι → C(Window H,ℝ)} {f : ι → ℝ → ℝ}
    (hf : ∀ i, LipschitzOnWith R (f i) (Icc 0 H))
    (hn : ∀ i, ∀ s ∈ Icc (0:ℝ) H, 0 ≤ f i s)
    (he : ∀ i s, m i s = f i s)
    (ht : ∑ i, runningMass (f i) H ≤ B) : m ∈ massBox ι H B R := by
  have hs (t : ι → Window H) : ∑ i, m i (t i) ≤ B := by
    refine le_trans (Finset.sum_le_sum ?_) ht
    intro i _
    obtain ⟨x,_,he',h⟩ := runningMass_attains (hf i).continuousOn (right_mem_Icc.mpr hH)
    rw [he i,he']
    exact h _ (t i).property
  refine ⟨fun i => ⟨fun t => ⟨?_,?_⟩,?_⟩,hs⟩
  · rw [he]
    exact hn _ _ t.property
  · exact (Finset.single_le_sum (f := fun i => m i t)
      (fun i _ => by rw [he]; exact hn _ _ t.property) (Finset.mem_univ i)).trans
        (hs (fun _ => t))
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [he,he,Subtype.dist_eq]
  exact (hf i).dist_le_mul _ s.property _ t.property


end Glass.Reverse12.Weighted.RateMap
