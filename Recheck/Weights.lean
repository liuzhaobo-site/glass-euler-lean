import Submission12

open Set Real Filter Glass Glass.Green12
open scoped Topology
noncomputable section
namespace Recheck21

-- (4.1) and (4.2) to (4.5). D fixes the pass constants before μ and b.
theorem pass_budget {D μ b : ℝ} {n : ℕ} (hμ : 0 < μ) (hb : 0 < b)
    (hsmall : D*μ^3 ≤ 1) (u : Fin (n+1) → ℝ × ℝ)
    (h : (∑ i, pairLength (meanJumps u i)) ≤ D*b^2*(μ*b)^5) :
    (∑ i, pairLength (meanJumps u i)) / (μ*b) ≤ (√μ*b^3)^2 := by
  rw [mul_pow,sq_sqrt hμ.le,div_le_iff₀ (by positivity : 0 < μ*b)]
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ μ^2*b^7 by positivity)]

-- We can take the parameter to be the vector of the n gap masses.
def weights (n : ℕ) (a : ℝ) := {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ a}
theorem compact_weights (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    IsCompact (weights n a) ∧ (weights n a).Nonempty := by
  have cc : IsClosed (weights n a) := by
    simp only [weights, ofPred_and,ofPred_forall]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_le (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  refine ⟨(isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => a)).of_isClosed_subset cc ?_,
    0,fun _ => le_rfl,by simpa using ha⟩
  intro x hx
  exact ⟨hx.1,fun i => (Finset.single_le_sum (f := x) (fun j _ => hx.1 j)
    (Finset.mem_univ i)).trans hx.2⟩

def encode {n : ℕ} (μ b : ℝ) (x : Fin n → ℝ) (i : Fin (n+1)) : ℝ × ℝ :=
  (∑ l : Fin n, if l.val < i.val then μ*b*x l else 0, 0)

theorem exact_input {n : ℕ} {μ b a : ℝ} (hμ : 0 < μ) (hb : 0 < b) :
    Continuous (fun x : weights n a => encode μ b x.val) ∧
    ∀ x : weights n a,
    (∑ i, pairLength (meanJumps (encode μ b x.val) i)) / (μ*b) ≤ a ∧
    ∀ k : ℕ, 0 < k → ∀ i : Fin n, ∀ r : ℕ, r ∈ gapCells k i →
      meshWeight k μ b (meanJumps (arcSamples (encode μ b x.val))) r = x.val i / (4*k) := by
  constructor
  · refine continuous_pi fun i => Continuous.prodMk (continuous_finsetSum _ fun l _ => ?_) continuous_const
    by_cases h : l.val < i.val
    · simp only [ite_eq_left h]
      exact continuous_const.mul ((continuous_apply l).comp continuous_subtype_val)
    simp only [ite_eq_right h]
    exact continuous_const
  intro x
  have he (i : Fin n) : pairLength (meanJumps (encode μ b x.val) i) = μ*b*x.val i := by
    have hd : (encode μ b x.val i.succ).1 - (encode μ b x.val i.castSucc).1 = μ*b*x.val i := by
      unfold encode
      simp only [Fin.val_succ,Fin.val_castSucc,← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli
        have hm : l.val < i.val+1 ↔ l.val < i.val := by
          have : l.val ≠ i.val := fun h => hli (Fin.ext h)
          omega
        simp only [hm,sub_self]
      · simp
    rw [pairLength,meanJumps,Prod.fst_sub,hd,Prod.snd_sub]
    have hx : 0 ≤ μ*b*x.val i := mul_nonneg (mul_pos hμ hb).le (x.property.1 i)
    simp [encode,Real.sqrt_sq hx]
  constructor
  · simp_rw [he]
    rw [← Finset.mul_sum,mul_div_cancel_left₀ _ (mul_pos hμ hb).ne']
    exact x.property.2
  intro k _ i r hr
  rw [mesh_inside _ _ _ hr,arc_step,he,mul_div_cancel_left₀ _ (mul_pos hμ hb).ne']

-- No need to weaken the profile to the product max norm in (4.8).
theorem grid_drop {γ b c R V H B L w e : ℝ} {n k N : ℕ}
    {u : Fin (n+1) → ℝ × ℝ} {Y : Path} {z : ℝ → ℝ}
    (hn : 0 < n) (hk : 0 < k) (hR : 0 ≤ R)
    (h : EndGrid γ b c R V H B L w e n N k (arcSamples u) Y z)
    {out : CellMeans n} (he : adjacent (midSamples n z) = adjacent out) :
    (∀ i, pairLength (meanJumps u i) / (c*b) ≤ -adjacent out i) ∧
    ‖adjacent out‖ ≤ R*b^6 ∧ (∃ d : ℝ, ∀ i, out i = midSamples n z i + d) := by
  obtain ⟨_,_,_,_,_,hd,ha,hv,hr⟩ := h
  refine ⟨?_,?_,(adjacent_eq_iff _ _).mp he.symm⟩
  · intro i
    rw [← he,← arc_step]
    exact Fixed12.gap_drop hn hk hd ha hr i
  rw [← he,PiLp.norm_eq_of_L1]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ R*b^6)).mp
  refine (variation_means hn z).trans ?_
  exact iInf_le_of_le ⟨z,Filter.EventuallyEq.rfl⟩
    ((eVariationOn.mono _ (subset_univ (Ioo 0 1))).trans hv)

end Recheck21
