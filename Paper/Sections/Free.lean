import Paper.Sections.Waiting
import Paper.Sections.Total

open Set MeasureTheory
namespace Glass

/-- Uniform across a compact set, including the free terminal entropy estimate. -/
theorem free_uniform_of_termination (term : TerminationTarget)
    {γ : ℝ} (hg : 1 < γ) {K : Set State} (hK : IsCompact K)
    (hk : K ⊆ {p | Physical γ p}) :
    ∃ c r A B : ℝ, 0 < c ∧ 0 < r ∧ 0 < A ∧ 0 < B ∧
    ∀ p ∈ K, ∀ L ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ r → 0 < δ → δ ≤ c*ρ →
    ∀ f, Near L p δ f → ∃ q, Reach γ L (A*(L*(1+δ/ρ^3))) p ρ f q ∧
      ‖q-p‖ ≤ ρ ∧ |entropy γ q - entropy γ p| ≤ B*δ := by
  obtain ⟨c₀,C,b₀,hc,hC,hb,step⟩ := term γ hg K hK hk
  obtain ⟨c,r,A,hc',hr,hA,choose⟩ := selection hc hC b₀ hb
  refine ⟨c,r,A,C/c₀,hc',hr,hA,by positivity,?_⟩
  intro p hp L ρ δ hL hρ hρ' hd hd' f hf
  obtain ⟨j,b,hj,hb',hbr,hjb,he,hsize,hcost⟩ := choose ρ δ hρ hρ' hd hd'
  rw [he] at hf
  obtain ⟨T,hT,hmax,q,hq,U,hu,hbudget,hi,hf',hs⟩ :=
    step p hp L b hL hb' hbr j hj hjb f hf
  have hbr' := budget_mono hbudget hsize
  have ht := right_mem_Icc.mpr hT.le
  have hμ : volume (Ioo 0 L) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hL).ne'
  have heq : ∀ᵐ x ∂dx L, U T x = q := hf'
  obtain ⟨x,_,hx,hv,hent⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ
    (heq.and ((near_ae hρ.le (hbr'.2 T ht)).and (hs T ht)))
  rw [hx] at hv hent
  have hreach : Reach γ L T p ρ f q := ⟨hT,hq,U,hu,hbr',hi,hf'⟩
  exact ⟨q,reach_wait hg hL hreach (hmax.trans ((mul_le_mul_of_nonneg_right hcost hL.le).trans_eq
      (by ring))), hv, hent.trans_eq (by rw [he]; field_simp)⟩

/-- Free arrival times have the predicted two-sided infimum bounds under P23.
Attainment is a separate compactness claim. -/
theorem free_inf_of_termination (term : TerminationTarget)
    {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ c r a A : ℝ, 0 < c ∧ 0 < r ∧ 0 < a ∧ 0 < A ∧
    ∀ L ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ r → 0 < δ → δ ≤ c*ρ →
      (FreeTimes γ L p ρ δ).Nonempty ∧
      a*(L*(1+δ/ρ^3)) ≤ sInf (FreeTimes γ L p ρ δ) ∧
      sInf (FreeTimes γ L p ρ δ) ≤ A*(L*(1+δ/ρ^3)) := by
  obtain ⟨c,r,A,hc,hr,hA,hup⟩ := free_upper_of_termination term hg hp
  obtain ⟨R,a,hR,ha,hlo⟩ := lower_bounds hg hp
  refine ⟨min c 1,min r R,a,A,lt_min hc one_pos,lt_min hr hR,ha,hA,?_⟩
  intro L ρ δ hL hρ hρ' hd hd'
  have hδ : δ ≤ R := hd'.trans ((mul_le_of_le_one_left hρ.le (min_le_right c 1)).trans
    (le_min_iff.mp hρ').2)
  have hi := hup L ρ δ hL hρ (le_min_iff.mp hρ').1 hd
    (hd'.trans (mul_le_mul_of_nonneg_right (min_le_left c 1) hρ.le))
  have hn : (FreeTimes γ L p ρ δ).Nonempty := ⟨_,hi⟩
  have hb : BddBelow (FreeTimes γ L p ρ δ) := ⟨0, fun _ ht => ht.1.le⟩
  exact ⟨hn, le_csInf hn (fun T => (hlo L T ρ δ hL hρ (le_min_iff.mp hρ').2 hd hδ).1),
    csInf_le hb hi⟩

end Glass

