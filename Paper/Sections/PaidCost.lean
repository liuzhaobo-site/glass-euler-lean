import Paper.Sections.FirstUnpaid
import Paper.Sections.ProjectionCost

/-! §9.2. The half-bracket ball covers the correction at every earlier
designated crossing. The integrated excess uses only the last generation.
The hypotheses concerning a label are needed only where its density is positive. -/
noncomputable section
open Real MeasureTheory Set
namespace Glass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {ω a c c₀ C : ℝ}

theorem paid_projection_point (hn : 1 ≤ n) (D W : ℕ → ℝ)
    {y F qₗ qᵣ : ℝ} {d bracket : E}
    (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) (h₀ : 0 < c₀)
    (hsmall : c₀ ≤ (a*c/(2*C))^2) (hω : 0 < ω)
    (hW : ∀ j, 1 ≤ j → j ≤ n → 0 ≤ W j) (hl : 0 ≤ qₗ)
    (hcost : ∀ k, k < n → (k = 0 ∨ y-ω ≤ D k) → ω * F ≤ W (k+1))
    (hd : ‖d‖ ≤ C*F)
    (hr : ∀ j, 1 ≤ j → j < n → D j < y-ω → c*W j/(√c₀*ω) ≤ qᵣ)
    (hb : a*qₗ*qᵣ ≤ ‖bracket‖) :
    projectionLoss (‖bracket‖/2) (qₗ • d) ≤ C*qₗ*W n/ω ∧
      (‖qₗ • d‖ ≤ ‖bracket‖/2 ∨ ‖qₗ • d‖ ≤ C*qₗ*W n/ω) := by
  obtain ⟨⟨j,_,hu,_,_,hj,hp⟩,he⟩ :=
    first_unpaid_projection hn D W ha hc hC h₀ hsmall hω hW hl hcost hd hr hb
  refine ⟨?_,?_⟩
  · rwa [projectionLoss_eq (by positivity : 0 ≤ ‖bracket‖/2)]
  · rcases hu.eq_or_lt with h | h
    · subst j
      right
      rw [norm_smul,Real.norm_of_nonneg hl]
      exact (mul_le_mul_of_nonneg_left hj hl).trans_eq (by ring)
    · exact Or.inl (hp h)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Correction and bracket in the middle row of (7.6), evaluated inside cell r. -/
def paidLoss (q : ι → ℝ → ℝ → ℝ) (d : ι → ℝ → E)
    (br : κ → ι → ℝ → ℝ → E) (r : κ) :=
  projectionTotal (fun i t x => ‖br r i t x‖/2) (fun i t x => q i t x • d i t)

/-- The estimate is uniform in the number of cells, labels and generations.
W r j is the weight at cell r and generation j, Y r j its designated centre. -/
theorem paid_cost {H C' V A M : ℝ} {I : κ → Set ℝ} {y : κ → ℝ}
    {Y : κ → ℕ → ℝ → ℝ} {W : κ → ℕ → ℝ} {F : κ → ι → ℝ → ℝ}
    {q : ι → ℝ → ℝ → ℝ} {qk : κ → ℝ → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
    {d : ι → ℝ → E} {br : κ → ι → ℝ → ℝ → E}
    (hn : 1 ≤ n) (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) (h₀ : 0 < c₀)
    (hsmall : c₀ ≤ (a*c/(2*C))^2) (hω : 0 < ω) (hC' : 0 ≤ C') (hV : 0 ≤ V)
    (hI : ∀ r, MeasurableSet (I r)) (hi : ∀ r, volume (I r) = ENNReal.ofReal ω)
    (hW : ∀ r j, 1 ≤ j → j ≤ n → 0 ≤ W r j)
    (hs : ∑ r, W r n ≤ A*M^2)
    (ht : ∀ r, ∀ x ∈ I r, IntegrableOn (fun t => Q t x) (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, Q t x) ≤ C'*V)
    (hmq : ∀ i, Measurable (fun z : ℝ × ℝ => q i z.1 z.2))
    (hmd : ∀ i, Measurable (fun t => ‖d i t‖))
    (hmb : ∀ r i, Measurable (fun z : ℝ × ℝ => ‖br r i z.1 z.2‖))
    (hq : ∀ r, ∀ x ∈ I r, ∀ t ∈ Ioo 0 H, (∀ i, 0 ≤ q i t x) ∧ ∑ i, q i t x ≤ Q t x)
    (hpoint : ∀ r, ∀ x ∈ I r, ∀ t ∈ Ioo 0 H, ∀ i, 0 < q i t x →
      (∀ k, k < n → (k = 0 ∨ y r-ω ≤ Y r k t) → ω*F r i t ≤ W r (k+1)) ∧
      ‖d i t‖ ≤ C*F r i t ∧
      (∀ j, 1 ≤ j → j < n → Y r j t < y r-ω → c*W r j/(√c₀*ω) ≤ qk r t x) ∧
      a*q i t x*qk r t x ≤ ‖br r i t x‖) :
    (∑ r, ∫ x in I r, ∫ t in Ioo 0 H, paidLoss q d br r t x) =
      (∑ r, ∫ t in Ioo 0 H, ∫ x in I r, paidLoss q d br r t x) ∧
    (∑ r, ∫ x in I r, ∫ t in Ioo 0 H, paidLoss q d br r t x) ≤ C*C'*A*V*M^2 := by
  let R := fun r i t x => ‖br r i t x‖/2
  let D := fun (_ : κ) i t x => q i t x • d i t
  have hR (r : κ) (i : ι) (t x : ℝ) : 0 ≤ R r i t x := by unfold R; positivity
  apply projection_cost (R := R) (D := D) (W := fun r => W r n)
    hI hi hω hC.le hC' hV (fun r => hW r n hn le_rfl) hs ht
  · intro r
    apply Measurable.aestronglyMeasurable
    apply projectionTotal_measurable (hR r)
    · exact fun i => ((hmb r i).comp measurable_swap).div_const _
    · intro i
      simp only [D,norm_smul]
      exact ((hmq i).comp measurable_swap).norm.mul ((hmd i).comp measurable_snd)
  · intro r x hx t ht'
    obtain ⟨hl,hQ⟩ := hq r x hx t ht'
    apply projectionTotal_density (q := fun i => q i t x) (fun i => hR r i t x)
      hω hC.le (hW r n hn le_rfl) hl hQ
    intro i
    rcases (hl i).eq_or_lt with h | h
    · left
      simpa only [D,← h,zero_smul,norm_zero] using hR r i t x
    · obtain ⟨hcost,hd,hr,hb⟩ := hpoint r x hx t ht' i h
      exact (paid_projection_point hn (fun j => Y r j t) (W r)
        ha hc hC h₀ hsmall hω (hW r) h.le hcost hd hr hb).2

end Glass
