import Paper.Sections.FullRow
import Paper.Sections.AllocatedMass

/-! §8.2. Cost for the actual pair of scalar rates that solves (7.6).
An omitted interaction may have positive input densities outside (0,1).
It contributes zero without requiring a row equation there. -/
open Finset Set MeasureTheory
namespace Glass

variable {ι κ ν Λ : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype Λ]
  {h A B σ q p D f y : ℝ} {L O I S T : GasMatrix} {u v b k : Λ → ℝ}

/-- Uniqueness identifies the given solution with the one certified by
the crossing rules. B is the upper coefficient in RowSolved. -/
theorem RowSolved.cost (he : RowSolved h A B σ q p D L O I S T)
    (heq : f • rowColumn D L O I + y • S = T)
    (hu : SplitLaw u) (hv : SplitLaw v) (hb : SplitLaw b) (hk : SplitLaw k) :
    (∑ l, |rowAllocation u v b k D f y l|) ≤ spendCoeff h B * (q*p) := by
  obtain ⟨f',y',_,huniq,_,_,_,hc⟩ := he
  obtain ⟨hf,hy⟩ := huniq f y heq
  rw [hf,hy]
  exact (hc hu hv hb hk).cost

/-- A cell may omit a pair, even for q*p > 0. Otherwise the weights
and the actual rates produce its allocation. -/
def SolvedPair (h B σ q p : ℝ) (F : Λ → ℝ) : Prop :=
  F = 0 ∨ ∃ (u v b k : Λ → ℝ) (A D f y : ℝ) (L O I S T : GasMatrix),
    SplitLaw u ∧ SplitLaw v ∧ SplitLaw b ∧ SplitLaw k ∧ (D = 0 ∨ D = 1) ∧
    RowSolved h A B σ q p D L O I S T ∧
    f • rowColumn D L O I + y • S = T ∧ F = rowAllocation u v b k D f y

theorem RowSolved.solvedPair (he : RowSolved h A B σ q p D L O I S T)
    (heq : f • rowColumn D L O I + y • S = T)
    (hu : SplitLaw u) (hv : SplitLaw v) (hb : SplitLaw b) (hk : SplitLaw k)
    (hd : D = 0 ∨ D = 1) :
    SolvedPair h B σ q p (rowAllocation u v b k D f y) :=
  Or.inr ⟨u,v,b,k,A,D,f,y,L,O,I,S,T,hu,hv,hb,hk,hd,he,heq,rfl⟩

theorem SolvedPair.cost {F : Λ → ℝ} (he : SolvedPair h B σ q p F)
    (hh : 0 < h) (hB : 0 ≤ B) (hq : 0 ≤ q) (hp : 0 ≤ p) :
    (∑ l, |F l|) ≤ spendCoeff h B * (q*p) := by
  rcases he with rfl|⟨u,v,b,k,A,D,f,y,L,O,I,S,T,hu,hv,hb,hk,_,hr,heq,rfl⟩
  · simp only [Pi.zero_apply,abs_zero,sum_const_zero]
    unfold spendCoeff
    positivity
  exact hr.cost heq hu hv hb hk

/-- The same output label can receive contributions from different pairs.
The three types are indexed separately, in the order AD, AK, KD. -/
def SolvedCell (h B : ℝ) (a : ι → ℝ) (d : κ → ℝ) (k : ν → ℝ) (F : Λ → ℝ) : Prop :=
  ∃ (ad : ι → κ → Λ → ℝ) (ak : ι → ν → Λ → ℝ) (kd : ν → κ → Λ → ℝ),
    (∀ i j, SolvedPair h B 1 (a i) (d j) (ad i j)) ∧
    (∀ i j, SolvedPair h B 1 (a i) (k j) (ak i j)) ∧
    (∀ i j, SolvedPair h B (-1) (k i) (d j) (kd i j)) ∧
    ∀ l, F l = (∑ i, ∑ j, ad i j l) + (∑ i, ∑ j, ak i j l) + (∑ i, ∑ j, kd i j l)

theorem SolvedCell.cost {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ} {F : Λ → ℝ}
    (he : SolvedCell h B a d k F) (hh : 0 < h) (hB : 0 ≤ B)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i) (hk : ∀ i, 0 ≤ k i) :
    (∑ l, |F l|) ≤ spendCoeff h B *
      ((∑ i, a i)*(∑ j, d j) + (∑ i, a i)*(∑ j, k j) + (∑ i, k i)*(∑ j, d j)) := by
  obtain ⟨ad,ak,kd,h₁,h₂,h₃,hF⟩ := he
  calc
    _ ≤ ∑ l, (|(∑ i, ∑ j, ad i j l)| + |(∑ i, ∑ j, ak i j l)| +
          |(∑ i, ∑ j, kd i j l)|) := by
      refine sum_le_sum fun l _ => ?_
      rw [hF]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add]
      exact add_le_add (add_le_add
        (pair_cost a d ad (fun i j => (h₁ i j).cost hh hB (ha i) (hd j)))
        (pair_cost a k ak (fun i j => (h₂ i j).cost hh hB (ha i) (hk j))))
        (pair_cost k d kd (fun i j => (h₃ i j).cost hh hB (hk i) (hd j)))

namespace TrialBand
variable {H V : ℝ} (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)

/-- Feed the same signed cell allocations into the existing space-time
spending and bootstrap estimates. -/
theorem trial_mass_of_solved {fa : ι → ℝ → ℝ → ℝ} {fd : κ → ℝ → ℝ → ℝ}
    {fk : ν → ℝ → ℝ → ℝ}
    (ha : a.Balances (fun l s => ∫ x, fa l s x))
    (hd : d.Balances (fun l s => ∫ x, fd l s x))
    (hk : k.Balances (fun l s => ∫ x, fk l s x))
    (hV : 0 < V) (hh : 0 < h) (hB : 0 ≤ B) (hsmall : 24*spendCoeff h B*V < 1)
    (h₀ : a.total 0 + d.total 0 + k.total 0 ≤ V)
    (hal : ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ 2*V →
      ∀ᵐ s ∂volume.restrict (Icc 0 t), (∀ l, Integrable (fa l s)) ∧
        (∀ l, Integrable (fd l s)) ∧ (∀ l, Integrable (fk l s)) ∧
        ∀ᵐ x, SolvedCell h B (a.labelDensity s x) (d.labelDensity s x) (k.labelDensity s x)
          (Sum.elim (Sum.elim (fun l => fa l s x) (fun l => fd l s x)) (fun l => fk l s x))) :
    ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ V + 24*spendCoeff h B*V^2 := by
  apply trial_mass_of_allocations a d k (fa := fa) (fd := fd) (fk := fk) ha hd hk hV
    (by unfold spendCoeff; positivity) hsmall h₀
  intro t ht htmp
  filter_upwards [hal t ht htmp,ae_restrict_mem measurableSet_Icc] with s hs hs'
  have hmem : s ∈ Icc 0 H := Icc_subset_Icc_right ht.2 hs'
  refine ⟨hs.1,hs.2.1,hs.2.2.1,?_⟩
  filter_upwards [hs.2.2.2] with x hx
  have hw := hx.cost hh hB
    (fun i => mul_nonneg (a.pos i s hmem) (a.nonneg i _))
    (fun i => mul_nonneg (d.pos i s hmem) (d.nonneg i _))
    (fun i => mul_nonneg (k.pos i s hmem) (k.nonneg i _))
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at hw
  exact hw

end TrialBand
end Glass
