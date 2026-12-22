import GridBudget12
import BackFamily12

/-! Auxiliary weights for the Euclidean convention in (6.5). The
backward solver reads its input through successive lengths only.
Arclength coordinates encode the two-dimensional Euclidean lengths
exactly in the existing input space. -/
noncomputable section
open Set Real MeasureTheory
namespace Glass.Green12
open New12 New12.Trains Reverse12.Weighted.RateMap

variable {n j k N : ℕ} {γ b c R V H B L w e : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}

def pairLength (v : ℝ × ℝ) := √(v.1^2+v.2^2)

theorem pairLength_euclidean (v : ℝ × ℝ) :
    pairLength v = ‖(!₂[v.1,v.2] : EuclideanSpace ℝ (Fin 2))‖ := by
  refine (sq_eq_sq₀ (sqrt_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change _ = v.1^2 + (v.2^2 + 0)
  rw [add_zero]

theorem pairLength_bounds (v : ℝ × ℝ) :
    ‖v‖ ≤ pairLength v ∧ pairLength v ≤ 2*‖v‖ := by
  have h₁ : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _
  have h₂ : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact le_max_right _ _
  constructor
  · rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
    constructor <;> apply le_sqrt_of_sq_le <;> rw [sq_abs] <;> nlinarith
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hx := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hx hy
  linarith only [hx,hy,sq_nonneg ‖v‖]

def arcSamples (u : Fin (n+1) → ℝ × ℝ) (i : Fin (n+1)) : ℝ × ℝ :=
  (∑ l : Fin n, if l.val < i.val then pairLength (meanJumps u l) else 0, 0)

theorem arc_continuous : Continuous (arcSamples (n := n)) := by
  refine continuous_pi fun i => ?_
  unfold arcSamples
  refine Continuous.prodMk (continuous_finsetSum _ fun l _ => ?_) continuous_const
  by_cases h : l.val < i.val
  · simp only [ite_eq_left h,pairLength,meanJumps]
    fun_prop
  simp only [ite_eq_right h]
  exact continuous_const

theorem arc_step (u : Fin (n+1) → ℝ × ℝ) (i : Fin n) :
    ‖meanJumps (arcSamples u) i‖ = pairLength (meanJumps u i) := by
  have h : (arcSamples u i.succ).1 - (arcSamples u i.castSucc).1 = pairLength (meanJumps u i) := by
    unfold arcSamples
    simp only [Fin.val_succ,Fin.val_castSucc,← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli
      have hm : l.val < i.val+1 ↔ l.val < i.val := by
        have : l.val ≠ i.val := fun h => hli (Fin.ext h)
        omega
      simp only [hm,sub_self]
    · simp
  have hn : 0 ≤ pairLength (meanJumps u i) := sqrt_nonneg _
  rw [meanJumps,Prod.norm_def,Prod.fst_sub,h,Prod.snd_sub,Real.norm_eq_abs,
    abs_of_nonneg hn]
  change max (pairLength (meanJumps u i)) ‖(0:ℝ)-0‖ = _
  rw [sub_self,norm_zero,max_eq_left hn]

theorem arc_weight (u : Fin (n+1) → ℝ × ℝ) (k : ℕ) (b c : ℝ)
    (i : Fin (10*(n+1)*k)) :
    meshWeights k c b (meanJumps (arcSamples u)) i =
      ∑ j : Fin n, if i.val ∈ gapCells k j then
        pairLength (meanJumps u j) / (c*b) / (4*k) else 0 := by
  simp only [meshWeights,meshWeight,arc_step]

theorem arc_total {X : Type} (u : X → Fin (n+1) → ℝ × ℝ) (x : X)
    (hk : 0 < k) (hb : 0 < b) (hc : 0 < c) :
    (∑ i, meshInput k (arcSamples ∘ u) c b x i) ≤ 2*(∑ i, meshInput k u c b x i) := by
  rw [meshInput_total _ _ _ hk,meshInput_total _ _ _ hk,← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [Function.comp_apply,arc_step]
  exact (pairLength_bounds _).2

def restoreInput (hb : 0 < b) (hc : 0 < c)
    {u : Coupled n j c b A → Fin (n+1) → ℝ × ℝ} {y : Coupled n j c b A → Locations j n}
    (r : BackUpdate γ b c R V H B L w e n j N A y (arcSamples ∘ u)) :
    BackUpdate γ b c R V H B L w e n j N A y u where
  move := r.move
  cont := r.cont
  z := r.z
  samples := r.samples
  k := r.k
  kpos := r.kpos
  atFixed x hx hr := by
    obtain ⟨Y,q,v,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := r.atFixed x hx hr
    refine ⟨Y,q,v,h₁,h₂,h₃,h₄,h₅,h₆,?_⟩
    intro i t ht ho
    refine le_trans ?_ (h₇ i t ht ho)
    refine div_le_div_of_nonneg_right ?_ (mesh_width_pos n r.kpos).le
    rw [Function.comp_apply,arc_weight,meshWeights,meshWeight]
    refine Finset.sum_le_sum fun l _ => ?_
    split
    · exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (pairLength_bounds _).1 (by positivity)) (by positivity)
    exact le_rfl

end Glass.Green12
