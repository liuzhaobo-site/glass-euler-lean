import Paper.Sections.OrdinaryColumn
import Paper.Sections.PrincipalColumns

/-! The actual integrated columns in (7.4). Indices record the base generator
and the two endpoints prescribed for the entropy coordinate. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

def ordinaryColumn (Z : ℝ → GasMatrix) (φ : ℝ → ℝ) (R : GasMatrix) :=
  ∫ x, Z x * (φ x • R) * (Z x)⁻¹

theorem ordinary_partial (Z : ℝ → GasMatrix) (φ : ℝ → ℝ) (R : GasMatrix) (m : ℝ) :
    (∫ x, Z x * deriv (fun u : ℝ => (u * φ x) • R) m * (Z x)⁻¹) = ordinaryColumn Z φ R := by
  unfold ordinaryColumn
  congr 1
  funext x
  rw [((hasDerivAt_id' m).mul_const (φ x) |>.smul_const R).deriv,one_mul]

inductive MassColumn (γ V : ℝ) (Z : ℝ → GasMatrix) :
    ℝ → ℝ → ℝ → ℝ → ℝ → GasMatrix → Prop where
  | a {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ι → ℝ) (m : ι → ℝ)
      (φ : ι → ℝ → ℝ) (l : ι)
      (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1) (hm : ∀ i, 0 ≤ m i) (ht : ∑ i, m i ≤ 2*V)
      (hi : ∀ i, Integrable (φ i)) (hn : ∀ i x, 0 ≤ φ i x) (hu : ∀ i, (∫ x, φ i x) = 1) :
      MassColumn γ V Z 1 0 (-1) 0 (4*shockCoeff γ*(∑ i, m i)^2)
        (principalColumn γ (-1) Z p m φ l)
  | d {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℝ)
      (φ : ι → ℝ → ℝ) (l : ι)
      (hm : ∀ i, 0 ≤ m i) (ht : ∑ i, m i ≤ 2*V)
      (hi : ∀ i, Integrable (φ i)) (hn : ∀ i x, 0 ≤ φ i x) (hu : ∀ i, (∫ x, φ i x) = 1) :
      MassColumn γ V Z (-1) 0 (-1) (-deriv (jump γ) (m l)) (-deriv (jump γ) (m l))
        (principalColumn γ 1 Z (fun i j => if i = j then 1 else 0) m φ l)
  | simple (a b t : ℝ) (φ : ℝ → ℝ)
      (h : (a = -1 ∧ b = 0 ∧ t = -1) ∨ (a = 0 ∧ b = -1 ∧ t = 0))
      (hi : Integrable φ) (hn : ∀ x, 0 ≤ φ x) (hu : (∫ x, φ x) = 1) :
      MassColumn γ V Z a b t b b (ordinaryColumn Z φ (gasGenerator γ a b t))
  | avg {ι : Type} [Fintype ι] (w : ι → ℝ) (φ : ι → ℝ → ℝ)
      (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
      (hi : ∀ i, Integrable (φ i)) (hn : ∀ i x, 0 ≤ φ i x) (hu : ∀ i, (∫ x, φ i x) = 1) :
      MassColumn γ V Z (-1) 0 (-1) 0 0
        (∑ i, w i • ordinaryColumn Z (φ i) (gasGenerator γ (-1) 0 (-1)))

theorem massColumns {γ : ℝ} (hg : 1 < γ) {P : GasMatrix} (hP : IsUnit P)
    {C : ℝ} (hC : 0 < C) :
    ∃ r c L : ℝ, 0 < r ∧ 0 < c ∧ 0 < L ∧
    ∀ A : GasMatrix, ‖A-P‖ ≤ r → ∀ V : ℝ, 0 ≤ V → V ≤ c →
    ∀ Z : ℝ → GasMatrix, Continuous Z → (∀ x, ‖Z x-A‖ ≤ C*V) →
    (∀ x, ∃ h t s : ℝ, h ≠ 0 ∧ s ≠ 0 ∧ Z x = triGroup h t s) →
    ∀ {a b t lo hi : ℝ} {M : GasMatrix}, MassColumn γ V Z a b t lo hi M →
    ‖M - A * gasGenerator γ a b t * A⁻¹‖ ≤ L*V ∧ columnQ γ M = a ∧ M 2 2 ∈ Icc lo hi := by
  obtain ⟨r,c,L,hr,hc,hL,h⟩ := principal_columns hg hP hC
  obtain ⟨s,d,K,hs,hd,hK,k⟩ := ordinary_columns hg hP hC
  refine ⟨min r s,min c d,max L K,by positivity,by positivity,by positivity,?_⟩
  intro A hA V hv hv' Z hcZ hz htri a b t lo hi M hM
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hA
  obtain ⟨hc₁,hc₂⟩ := le_min_iff.mp hv'
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left L K) hv
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right L K) hv
  specialize k A hr₂ V hv hc₂ Z hcZ hz
  cases hM with
  | a p m φ l hp hm ht hi hn hu =>
    obtain ⟨he,hq,ha,_⟩ := h A hr₁ V hv hc₁ Z hcZ hz htri (-1) (Or.inl rfl)
      p m hp hm ht φ hi hn hu l
    simp only [neg_neg] at he hq
    exact ⟨he.trans h₁,hq,ha rfl⟩
  | d m φ l hm ht hi hn hu =>
    obtain ⟨he,hq,_,hd'⟩ := h A hr₁ V hv hc₁ Z hcZ hz htri 1 (Or.inr rfl)
      (fun i j => if i = j then 1 else 0) m (by intros; split <;> simp) hm ht φ hi hn hu l
    have eq := hd' rfl (by intros; rfl)
    exact ⟨he.trans h₁,hq,eq.ge,eq.le⟩
  | simple a b t φ hR hi hn hu =>
    obtain ⟨hint,he⟩ := k (gasGenerator γ a b t)
      (by rcases hR with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp) φ hi hn hu
    obtain ⟨hq,hs'⟩ := ordinary_column_entries htri hu γ a b t hint
    exact ⟨he.trans h₂,columnQ_eq hg (hq.trans (by rw [ordinaryColumn,hs'])),hs'.ge,hs'.le⟩
  | avg w φ hw hs' hi hn hu =>
    have hd' (i) := k _ (Or.inl rfl) (φ i) (hi i) (hn i) (hu i)
    have hd₀ := weighted_d_column (A := A) (γ := γ) (L := K) (V := V)
      (D := fun i => ordinaryColumn Z (φ i) (gasGenerator γ (-1) 0 (-1))) hw hs'
      (fun i => (hd' i).2) (fun i => by
        simpa only [ordinaryColumn,mul_neg_one,mul_zero,add_zero] using
          ordinary_column_entries htri (hu i) γ (-1) 0 (-1) (hd' i).1)
    obtain ⟨he,hq,hs₀⟩ := hd₀
    exact ⟨he.trans h₂,columnQ_eq hg (by rw [hs₀,hq]; ring),hs₀.ge,hs₀.le⟩

end Glass
