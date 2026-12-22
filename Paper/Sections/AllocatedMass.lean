import Paper.Sections.RowCost
import Paper.Sections.Spend

/-! The provisional total mass estimate from the crossing equations.
Each allocation uses the actual three-family label sum. The inputs
are algebraic bounds on columns and brackets, not rate or cost bounds. -/
noncomputable section
open Finset Set MeasureTheory
namespace Glass
variable {ι κ ν L : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype L]

def AllocatedPair (h A q p : ℝ) (F : L → ℝ) : Prop :=
  ∃ (u v b k : L → ℝ) (D a₁ a₂ a₃ a₄ f y z r s : ℝ),
    SplitLaw u ∧ SplitLaw v ∧ SplitLaw b ∧ SplitLaw k ∧ (D = 0 ∨ D = 1) ∧
    NearCrossing h a₁ a₂ a₃ a₄ ∧ 0 ≤ z ∧ z ≤ A*(q*p) ∧ |r| ≤ z/2 ∧ |s| ≤ z/2 ∧
    (crossingEq a₁ a₂ a₃ a₄ (-z+r) s f y ∨ crossingEq a₁ a₂ a₃ a₄ (z+r) s f y) ∧
    F = rowAllocation u v b k D f y

theorem AllocatedPair.cost {h A q p : ℝ} {F : L → ℝ} (ha : AllocatedPair h A q p F) :
    ∑ i, |F i| ≤ spendCoeff h A * (q*p) := by
  obtain ⟨u,v,b,k,D,a₁,a₂,a₃,a₄,f,y,z,r,s,hu,hv,hb,hk,hD,hc,hz,hB,hr,hs,he,rfl⟩ := ha
  exact row_cost hu hv hb hk hD hc hz hB hr hs he

def LocalAllocation (h A : ℝ) (a : ι → ℝ) (d : κ → ℝ) (k : ν → ℝ)
    (F : L → ℝ) : Prop :=
  ∃ (ad : ι → κ → L → ℝ) (ak : ι → ν → L → ℝ) (kd : ν → κ → L → ℝ),
    (∀ i j, AllocatedPair h A (a i) (d j) (ad i j)) ∧
    (∀ i j, AllocatedPair h A (a i) (k j) (ak i j)) ∧
    (∀ i j, AllocatedPair h A (k i) (d j) (kd i j)) ∧
    ∀ l, F l = (∑ i, ∑ j, ad i j l) + (∑ i, ∑ j, ak i j l) + (∑ i, ∑ j, kd i j l)

theorem LocalAllocation.cost {h A : ℝ} {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ}
    {F : L → ℝ} (ha : LocalAllocation h A a d k F) :
    ∑ l, |F l| ≤ spendCoeff h A *
      ((∑ i, a i)*(∑ j, d j) + (∑ i, a i)*(∑ j, k j) + (∑ i, k i)*(∑ j, d j)) := by
  obtain ⟨ad,ak,kd,h₁,h₂,h₃,he⟩ := ha
  calc
    _ ≤ ∑ l, (|(∑ i, ∑ j, ad i j l)| + |(∑ i, ∑ j, ak i j l)| +
          |(∑ i, ∑ j, kd i j l)|) := by
      refine sum_le_sum fun l _ => ?_
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add]
      exact add_le_add (add_le_add (pair_cost a d ad (fun i j => (h₁ i j).cost))
        (pair_cost a k ak (fun i j => (h₂ i j).cost))) (pair_cost k d kd (fun i j => (h₃ i j).cost))

namespace TrialBand
variable {H V h A : ℝ} (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)

def labelDensity {i : SpeedBand} (F : TrialBand ι i H) (s x : ℝ) (l : ι) :=
  F.m l s * F.φ l (x-F.X l s)

theorem trial_mass_of_rows {fa : ι → ℝ → ℝ → ℝ} {fd : κ → ℝ → ℝ → ℝ}
    {fk : ν → ℝ → ℝ → ℝ}
    (ha : a.Balances (fun l s => ∫ x, fa l s x))
    (hd : d.Balances (fun l s => ∫ x, fd l s x))
    (hk : k.Balances (fun l s => ∫ x, fk l s x))
    (hV : 0 < V) (hh : 0 < h) (hA : 0 ≤ A) (hsmall : 24*spendCoeff h A*V < 1)
    (h₀ : a.total 0 + d.total 0 + k.total 0 ≤ V)
    (hal : ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ 2*V →
      ∀ᵐ s ∂volume.restrict (Icc 0 t), (∀ l, Integrable (fa l s)) ∧
        (∀ l, Integrable (fd l s)) ∧ (∀ l, Integrable (fk l s)) ∧
        ∀ᵐ x, LocalAllocation h A (a.labelDensity s x) (d.labelDensity s x) (k.labelDensity s x)
          (Sum.elim (Sum.elim (fun l => fa l s x) (fun l => fd l s x)) (fun l => fk l s x))) :
    ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ V + 24*spendCoeff h A*V^2 := by
  apply trial_mass_of_allocations a d k (fa := fa) (fd := fd) (fk := fk) ha hd hk hV
    (by unfold spendCoeff; positivity) hsmall h₀
  intro t ht htmp
  filter_upwards [hal t ht htmp] with s hs
  refine ⟨hs.1,hs.2.1,hs.2.2.1,?_⟩
  filter_upwards [hs.2.2.2] with x hx
  have hw := hx.cost
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at hw
  exact hw

end TrialBand
end Glass

