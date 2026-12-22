import Paper.Sections.CellIntegral
import Paper.Sections.EnvelopeSupport

/-! §9.3. The unprojected contribution integrated over all cells
is precisely the cut derivative at fixed masses. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ H t w : ℝ} {L N : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {U : Path} {l : Fin L}


theorem same_correction (hc : IsCutProfile H₀) (hw : 0 < w)
    (k : waveGroup a H₀ w t l) :
    groupCorrection γ a U H₀ w t k = groupCorrection γ a U H₀ w t l := by
  let p := groupWeight H₀ w (fun i => a.X i 0) t
  have h := group_equivalence hc hw (fun i => a.X i 0) t
  have he : (fun i => 0 < p k i) = (fun i => 0 < p l i) := by
    funext i
    exact propext ⟨h.trans k.property,h.trans (h.symm k.property)⟩
  let D := fun q : Fin L → Prop => cutAverage
    (fun i : Subtype q => a.m i t) (fun i x => a.labelDensity t x i)
    (fun x => stateMatrix γ (U t x))
    (fun i => deriv (fun s => shockField γ (-1)
      (blendMass (groupWeight H₀ w (fun i => a.X i 0) s) (fun j => a.m j t) i.val)) t)
  exact congrArg D he

def cutSlope (γ : ℝ) (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ)
    (w t : ℝ) (l : Fin L) :=
  deriv (fun s => shockField γ (-1)
    (blendMass (groupWeight H₀ w (fun i => a.X i 0) s) (fun j => a.m j t) l)) t

theorem group_cut_balance (hN : 0 < N) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ (meshWidth 0 N))
    (he : envelopeHits a H₀ (meshWidth 0 N) t l)
    (hφ : IsLeafKernel φ) (hf : ∀ i, a.φ i = leafShape φ (meshWidth 0 N ^ 5)) :
    let Z := fun x => stateMatrix γ (U t x)
    let I := waveGroup a H₀ (meshWidth 0 N) t l
    (∑ k : I, ∑ u : Fin (10*N), ∫ x, cellCorrection γ a U H₀ N u k t x) =
      ∑ k : I, ∫ x, a.labelDensity t x k • (Z x * cutSlope γ a H₀ (meshWidth 0 N) t k *
        (Z x)⁻¹) := by
  intro Z I
  let D := groupCorrection γ a U H₀ (meshWidth 0 N) t l
  calc
    _ = ∑ k : I, a.m k t • D := by
      apply Finset.sum_congr rfl
      intro k _
      rw [cell_correction_integral hN ht (envelope_supported hc hw ht hs he hφ hf k),
        same_correction hc hw.1 k]
    _ = _ := by
      rw [← Finset.sum_smul]
      exact cut_average_smul (m := fun k : I => a.m k t)
        (q := fun k x => a.labelDensity t x k)
        (fun k x => a.density_pos ht x k) (fun k => (a.label_spec ht k).2.2)
        (fun k => a.label_mass k) Z (fun k => cutSlope γ a H₀ (meshWidth 0 N) t k)

end Glass
