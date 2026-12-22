import Paper.Sections.SolvedLoss
import Paper.Sections.LeafFactors
import Paper.Sections.AllocatedMass

/-! Input allocations in (7.6). A principal a receives f, a designated
d loses f, a d in the final row receives f. Births and charges are separate. -/
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
namespace Glass

def AcousticShare (h B q p g : ℝ) : Prop :=
  g = 0 ∨ ∃ (A σ a b D f y : ℝ) (L O I S T : GasMatrix),
    0 < A ∧ (σ = 1 ∨ σ = -1) ∧ 0 ≤ a ∧ 0 ≤ b ∧ a*b = q*p ∧
    RowSolved h A B σ a b D L O I S T ∧ f • rowColumn D L O I + y • S = T ∧
    (g = f ∨ g = -f)

variable {h B q p g : ℝ}

theorem AcousticShare.bound (hr : AcousticShare h B q p g)
    (hh : 0 < h) (hB : 0 ≤ B) (hq : 0 ≤ q) (hp : 0 ≤ p) :
    |g| ≤ 2*B/h*q*p := by
  rcases hr with rfl|⟨A,σ,a,b,D,f,y,L,O,I,S,T,hA,hσ,ha,hb,he,hs,ht,hg⟩
  · rw [abs_zero]
    positivity
  have hc := (hs.coefficients ht hh hA ha hb hσ).2.1
  rw [mul_assoc (2*B/h),he,← mul_assoc] at hc
  rcases hg with rfl|rfl
  · exact hc
  · rwa [abs_neg]

variable {ι κ : Type} [Fintype ι] [Fintype κ] {i j j₂ : SpeedBand} {H V : ℝ}
    (F : TrialBand ι j H) (G : TrialBand κ j₂ H)

theorem share_sum {t x : ℝ} (ht : t ∈ Icc 0 H)
    (hh : 0 < h) (hB : 0 ≤ B) (hq : 0 ≤ q)
    {a : ι → ℝ} (ha : ∀ l, AcousticShare h B q (F.labelDensity t x l) (a l)) :
    |∑ l, a l| ≤ 2*B/h*q*bandDensity F.X F.m F.φ t x := by
  unfold bandDensity
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
    (ha l).bound hh hB hq ?_)
  exact mul_nonneg (F.pos l t ht) (F.nonneg _ _)

def LeafShares (h B : ℝ) (m Y φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
  ∃ (a : ι → ℝ) (b : κ → ℝ),
    (∀ l, AcousticShare h B (max (m t) 0 * φ (x-Y t)) (F.labelDensity t x l) (a l)) ∧
    (∀ l, AcousticShare h B (max (m t) 0 * φ (x-Y t)) (G.labelDensity t x l) (b l)) ∧
    u t x = (∑ l, a l) + ∑ l, b l

theorem LeafShares.bound {m Y φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hh : 0 < h) (hB : 0 ≤ B) (hn : ∀ x, 0 ≤ φ x)
    (hc : LeafShares F G h B m Y φ u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, |u t x| ≤ (2*B/h) * (max (m t) 0 * φ (x-Y t)) *
      (bandDensity F.X F.m F.φ t x + bandDensity G.X G.m G.φ t x) := by
  filter_upwards [hc,ae_restrict_mem measurableSet_Icc] with t ht ht'
  filter_upwards [ht] with x hx
  obtain ⟨a,b,ha,hb,he⟩ := hx
  rw [he,mul_add]
  have hp : 0 ≤ max (m t) 0 * φ (x-Y t) := mul_nonneg (le_max_right _ _) (hn _)
  exact (abs_add_le _ _).trans (add_le_add (share_sum F ht' hh hB hp ha)
    (share_sum G ht' hh hB hp hb))

end Glass
