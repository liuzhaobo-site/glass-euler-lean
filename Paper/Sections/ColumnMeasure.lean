import Paper.Sections.MeshRows

/-! §9.3. Measurability of the integrated columns at fixed mesh.
The derivative in a principal column is taken in the mass variable,
so no time differentiability of a trial is required. -/
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {γ H : ℝ} {H₀ : ℝ → ℝ}

theorem gasMatrix_inv_measurable : Measurable (fun A : GasMatrix => A⁻¹) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  have hd : Continuous (fun A : GasMatrix => A.det) := continuous_id.matrix_det
  have ha : Continuous (fun A : GasMatrix => A.adjugate) := continuous_id.matrix_adjugate
  exact hd.measurable.inv.smul ha.measurable

namespace TrialBand
variable {ι : Type} {i : SpeedBand} (a : TrialBand ι i H) {Z : ℝ → ℝ → GasMatrix}

theorem ordinaryColumn_measurable (hz : Measurable (Function.uncurry Z))
    (l : ι) (hx : Measurable (a.X l)) (R : GasMatrix) :
    Measurable (fun t => ordinaryColumn (Z t) (fun x => a.φ l (x-a.X l t)) R) := by
  have hs : Measurable (fun z : ℝ × ℝ => a.φ l (z.2-a.X l z.1)) :=
    (a.shape l).measurable.comp (measurable_snd.sub (hx.comp measurable_fst))
  have hu := (hz.mul (hs.smul (measurable_const (a := R)))).mul
    (gasMatrix_inv_measurable.comp hz)
  exact (hu.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem principalColumn_measurable [Fintype ι] [DecidableEq ι]
    (hg : 1 < γ) (ε : ℝ) (hz : Measurable (Function.uncurry Z))
    {p : ℝ → ι → ι → ℝ} (hp : ∀ i j, Measurable (fun t => p t i j))
    (hm : ∀ i, Measurable (a.m i)) (hx : ∀ i, Measurable (a.X i)) (l : ι) :
    Measurable (fun t => principalColumn γ ε (Z t) (p t) (fun i => a.m i t)
      (fun i x => a.φ i (x-a.X i t)) l) := by
  let m := fun t i => a.m i t
  let f := fun t i x => a.φ i (x-a.X i t)
  have hs (i) : Measurable (fun z : ℝ × ℝ => f z.1 i z.2) :=
    (a.shape i).measurable.comp (measurable_snd.sub ((hx i).comp measurable_fst))
  have hb (i) : Measurable (fun z : ℝ × ℝ => blendMass (p z.1) (m z.1) i) :=
    Finset.measurable_fun_sum _ fun j _ => ((hp i j).mul (hm j)).comp measurable_fst
  have hf := (shockField_smooth hg ε).continuous.measurable
  have hd := ((shockField_smooth hg ε).continuous_deriv (by simp)).measurable
  have hc : Measurable (fun z : ℝ × ℝ => blendColumn γ ε (p z.1) (f z.1) (m z.1) l z.2) := by
    apply ((hs l).smul (hf.comp (hb l))).add
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((((hm i).comp measurable_fst).mul (hs i)).mul ((hp i l).comp measurable_fst)).smul
        (hd.comp (hb i))
  have hu := (hz.mul hc).mul (gasMatrix_inv_measurable.comp hz)
  change Measurable (fun t => principalColumn γ ε (Z t) (p t) (m t) (f t) l)
  unfold principalColumn
  simp_rw [fun t x => (blendField_partial hg ε (p t) (f t) (m t) l x).deriv]
  exact (hu.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end TrialBand

variable {L N n : ℕ} {κ ν : Type} [Fintype κ]
    {F : MeshRun (Fin L) κ ν N n H}

theorem TrialRun.Observables.meshColumns_measurable (ho : F.Observables γ)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (S : Finset κ) (e : Labels (Fin L) κ ν) :
    Measurable (fun t => meshColumns γ F H₀ S t e) := by
  rcases e with (l|i)|k
  · exact F.a.principalColumn_measurable hg (-1) ho.matrix
      (p := groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0))
      (fun l j => (groupWeight_smooth hc _ _ l j).continuous.measurable) ho.ma ho.xa l
  · by_cases hi : i ∈ S
    · simp only [meshColumns,Sum.elim_inl,Sum.elim_inr,ite_eq_left hi]
      exact F.d.principalColumn_measurable hg 1 ho.matrix
        (p := fun _ i j => if i = j then 1 else 0)
        (fun _ _ => measurable_const) ho.md ho.xd i
    · simp only [meshColumns,Sum.elim_inl,Sum.elim_inr,ite_eq_right hi]
      exact F.d.ordinaryColumn_measurable ho.matrix i (ho.xd i) (gasGenerator γ (-1) 0 (-1))
  · exact F.k.ordinaryColumn_measurable ho.matrix k (ho.xk k) (gasGenerator γ 0 (-1) 0)

theorem TrialRun.Observables.measurable_meshColumns (ho : F.Observables γ)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (S : Finset κ) :
    Measurable (meshColumns γ F H₀ S) :=
  Measurable.of_eval (ho.meshColumns_measurable hg hc S)

end Glass
