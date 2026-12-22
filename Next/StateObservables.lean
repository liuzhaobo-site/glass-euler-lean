import Next.StateAssembly

/-! §§7.2–8.4. Measurable observations of the assembled trial, its
generators, and a common full-measure set for the two moving families. -/
noncomputable section
open Set Real MeasureTheory
open scoped NNReal Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

local instance obsMatrixSpace : MeasurableSpace GasMatrix := borel GasMatrix
local instance obsMatrixBorel : BorelSpace GasMatrix := ⟨rfl⟩

variable {H : ℝ} {N n : ℕ} {φ : ℝ → ℝ} {v : ℝ → EState H N n}
    {M : ℝ≥0} (γ : ℝ) (H₀ : ℝ → ℝ)
    (hl : LipschitzOnWith M v (Icc 0 H)) (hs : AcousticPaths H N n v)
    (hφ : IsLeafKernel φ) (hw' : 0 < meshWidth 0 N)
    (P : Allocation H N n) (U : Path)

theorem assembled_generators :
    MeshGenerators γ (assemble γ H₀ hl hs hφ hw' P U) H₀ (principalSet H N n) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem assembled_flow :
    ∀ᵐ t ∂dx H, CenterFlow (assemble γ H₀ hl hs hφ hw' P U) t := by
  let F := assemble γ H₀ hl hs hφ hw' P U
  have hd := ae_all_iff.mpr (bandSpeed_deriv F.a F.d F.k)
  apply ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
  filter_upwards [hd] with t ht
  exact ⟨fun i => ht (la i),fun j => ht (ld j)⟩

private theorem spatialField_measurable {L : ℕ} {κ ν : Type}
    (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H) (w : ℝ) (S : Finset κ)
    (hg : 1 < γ) (hc : IsCutProfile H₀)
    (ha : ∀ i, Measurable (a.m i)) (hd : ∀ i, Measurable (d.m i))
    (l : Labels (Fin L) κ ν) :
    Measurable (fun t => spatialField γ a d H₀ w S t l) := by
  rcases l with (i|i)|i
  · have hb : Measurable (fun t =>
        blendMass (groupWeight H₀ w (fun j => a.X j 0) t) (fun j => a.m j t) i) :=
      Finset.measurable_fun_sum _ fun j _ =>
        (groupWeight_smooth hc w (fun k => a.X k 0) i j).continuous.measurable.mul (ha j)
    exact (shockField_smooth hg (-1)).continuous.measurable.comp hb
  · have hb : Measurable (fun t => if i ∈ S then d.m i t else 0) := by
      by_cases hi : i ∈ S
      · simpa only [ite_eq_left hi] using hd i
      · simp only [ite_eq_right hi]
        exact measurable_const
    exact (shockField_smooth hg 1).continuous.measurable.comp hb
  · exact measurable_const

theorem assembled_observables (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hv : Continuous v) (hm : Measurable (Function.uncurry (trialZ γ U))) :
    (assemble γ H₀ hl hs hφ hw' P U).Observables γ := by
  let F := assemble γ H₀ hl hs hφ hw' P U
  have hmass (l : FieldLabel H N n) :
      Measurable (fun t => max (balanceCLM l (v t)) 0) :=
    ((balanceCLM l).continuous.comp hv).measurable.max measurable_const
  have ha : ∀ i, Measurable (F.a.m i) := fun i => hmass (la i)
  have hd : ∀ i, Measurable (F.d.m i) := fun i => hmass (ld i)
  exact ⟨hm,fun i => ((aCenterCLM i).continuous.comp hv).measurable,ha,
    fun i => ((dCenterCLM i).continuous.comp hv).measurable,hd,
    fun _ => measurable_const,fun i => hmass (lk i),bandSpeed_measurable F.a F.d F.k,
    spatialField_measurable γ H₀ F.a F.d (meshWidth 0 N) (principalSet H N n) hg hc ha hd⟩

end Glass.LeafTable
