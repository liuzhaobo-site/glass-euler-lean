import Paper.Sections.CutPrimitive
import Paper.Sections.CutVariation

/-! §9.3. The primitive of the full cut error on the material interval.
All positive-weight classes are counted once, including classes outside
the interval, whose primitives can be normalized to zero. -/
noncomputable section
open MeasureTheory Set
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H t w M : ℝ} {L N : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {U : Path} {l : Fin L}

/-- The same representatives work for norms and for matrix increments. -/
theorem wave_group_partition (a : TrialBand (Fin L) .a H) (t : ℝ)
    (hc : IsCutProfile H₀) (hw : 0 < w) :
    ∃ (R : Finset (Finset (Fin L))) (rep : ↥R → Fin L),
      ∀ {E : Type} [AddCommMonoid E] (f : Fin L → E),
        (∑ s : ↥R, ∑ i : waveGroup a H₀ w t (rep s), f i) = ∑ i, f i := by
  let Y := fun i => a.X i 0
  let p := groupWeight H₀ w Y t
  let G (l : Fin L) := Finset.univ.filter fun i => 0 < p l i
  let R := Finset.univ.image G
  let g (i : Fin L) : ↥R := ⟨G i,Finset.mem_image_of_mem G (Finset.mem_univ _)⟩
  have hr (s : ↥R) : ∃ l, G l = s.val := by
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp s.property
    exact ⟨l,hl⟩
  choose rep hrep using hr
  have he := group_equivalence hc hw Y t
  have hmem (s : ↥R) (i : Fin L) :
      i ∈ Finset.univ.filter (fun i => g i = s) ↔ 0 < p (rep s) i := by
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _),Subtype.ext_iff]
    change G i = s.val ↔ _
    rw [← hrep s]
    constructor
    · intro h
      have hi : i ∈ G i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.refl _⟩
      rw [h] at hi
      exact (Finset.mem_filter.mp hi).2
    intro hp
    ext j
    simp only [G,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨he.trans hp,he.trans (he.symm hp)⟩
  refine ⟨R,rep,?_⟩
  intro E _ f
  rw [← Finset.sum_fiberwise Finset.univ g f]
  exact Finset.sum_congr rfl fun s _ => (Finset.sum_subtype _ (hmem s) f).symm

theorem cell_variation_sum (hN : 0 < N) (ht : t ∈ Icc 0 H) (l : Fin L) :
    (∑ u : Fin (10*N), ∫ x, ‖cellCorrection γ a U H₀ N u l t x‖) ≤
      correctionVariation γ a U H₀ (meshWidth 0 N) t l := by
  let D := groupCorrection γ a U H₀ (meshWidth 0 N) t l
  have hi : Integrable (fun x => ‖a.labelDensity t x l • D‖) :=
    ((a.label_spec ht l).2.2.smul_const D).norm
  unfold cellCorrection
  simp_rw [norm_indicator_eq_indicator_norm,meshCell,integral_indicator measurableSet_Icc]
  exact (integral_mesh_sum hN hi).trans_le
    (setIntegral_le_integral hi (ae_of_all _ fun _ => norm_nonneg _))

theorem cut_leaf_variation (hN : 0 < N)
    (ht : t ∈ Icc 0 H)
    (hZ : Continuous (fun x => stateMatrix γ (U t x)))
    (hu : ∀ x, IsUnit (stateMatrix γ (U t x))) (hM : 0 ≤ M)
    (hz : ∀ x, ‖stateMatrix γ (U t x)‖ ≤ M)
    (hz' : ∀ x, ‖(stateMatrix γ (U t x))⁻¹‖ ≤ M) (l : Fin L) :
    (∫ x, ‖cutLeafSource γ a U H₀ N t l x‖) ≤
      cutVariation γ a U H₀ (meshWidth 0 N) t l +
      correctionVariation γ a U H₀ (meshWidth 0 N) t l := by
  let R := cutSlope γ a H₀ (meshWidth 0 N) t l
  let Z := fun x => stateMatrix γ (U t x)
  let G := fun x => a.labelDensity t x l • (Z x * R * (Z x)⁻¹)
  let D := fun u => cellCorrection γ a U H₀ N u l t
  have hi : Integrable G := cut_average_integrable (q := fun i x => a.labelDensity t x i)
    (fun i => (a.label_spec ht i).2.1) (fun i => (a.label_spec ht i).2.2)
    hZ hu hM hz hz' l R
  have hd (u : Fin (10*N)) (_ : u ∈ Finset.univ) : Integrable (fun x => ‖D u x‖) :=
    (cell_correction_integrable ht u l).norm
  have hs := integrable_finsetSum _ hd
  calc
    _ ≤ ∫ x, (‖G x‖ + ∑ u, ‖D u x‖) := by
      apply integral_mono (cut_leaf_integrable ht hZ hu hM hz hz' l).norm (hi.norm.add hs)
      exact fun x => (norm_sub_le (G x) (∑ u, D u x)).trans
        (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ _ := by
      rw [integral_add hi.norm hs,integral_finsetSum _ hd]
      exact add_le_add le_rfl (cell_variation_sum hN ht l)

private theorem integral_group_le {ι : Type} [Fintype ι] {μ : Measure ℝ} (f : ι → ℝ → GasMatrix)
    (hi : ∀ i, Integrable (f i) μ) :
    (∫ x, ‖∑ i, f i x‖ ∂μ) ≤ ∑ i, ∫ x, ‖f i x‖ ∂μ := by
  rw [← integral_finsetSum _ fun i _ => (hi i).norm]
  exact integral_mono (integrable_finsetSum _ fun i _ => hi i).norm
    (integrable_finsetSum _ fun i _ => (hi i).norm) (fun x => norm_sum_le _ _)

theorem cut_aggregate
    (hN : 0 < N) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ (meshWidth 0 N))
    (hφ : IsLeafKernel φ) (hf : ∀ i, a.φ i = leafShape φ (meshWidth 0 N ^ 5))
    (hZ : Continuous (fun x => stateMatrix γ (U t x)))
    (hu : ∀ x, IsUnit (stateMatrix γ (U t x))) (hM : 0 ≤ M)
    (hz : ∀ x, ‖stateMatrix γ (U t x)‖ ≤ M)
    (hz' : ∀ x, ‖(stateMatrix γ (U t x))⁻¹‖ ≤ M) :
    ∃ P : ℝ → GasMatrix, IntegrableOn P (Ioo 0 1) ∧
      (∫ x in Ioo (0:ℝ) 1, ‖P x‖) ≤ meshWidth 0 N *
        (2*M^2 * cutSpeedSum γ (groupWeight H₀ (meshWidth 0 N) (fun i => a.X i 0))
          (fun s i => a.m i s) t) ∧
      ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1,
        P x - P y = ∫ z in y..x, ∑ l, cutLeafSource γ a U H₀ N t l z := by
  obtain ⟨R,rep,hr⟩ := wave_group_partition a t hc hw.1
  let f := cutLeafSource γ a U H₀ N t
  let g := fun s : ↥R => cutGroupSource γ a U H₀ N t (rep s)
  let P := fun s : ↥R => cutPrimitive γ a U H₀ N t (rep s)
  have hi (l) : Integrable (f l) := cut_leaf_integrable ht hZ hu hM hz hz' l
  have hg (s) : Integrable (g s) := cut_group_integrable ht hZ hu hM hz hz' (rep s)
  have hp (s) := cut_primitive_control hN hc hw ht hs hφ hf hZ hu hM hz hz' (rep s)
  have hj (s) : IntegrableOn (P s) (Ioo 0 1) := (hp s).1.integrableOn
  refine ⟨fun x => ∑ s, P s x,integrable_finsetSum _ fun s _ => hj s,?_,?_⟩
  · refine (integral_group_le P hj).trans ?_
    calc
      _ ≤ ∑ s, meshWidth 0 N * (∫ x, ‖g s x‖) :=
        Finset.sum_le_sum fun s _ => (hp s).2.1
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hw.1.le
        calc
          _ ≤ ∑ s : ↥R, ∑ i : waveGroup a H₀ (meshWidth 0 N) t (rep s), (∫ x, ‖f i x‖) :=
            Finset.sum_le_sum fun s _ => integral_group_le (fun i : waveGroup a H₀
              (meshWidth 0 N) t (rep s) => f i) (fun i => hi i)
          _ = ∑ l, (∫ x, ‖f l x‖) := hr (fun l => ∫ x, ‖f l x‖)
          _ ≤ _ := by
            refine le_trans ?_ (total_cut_variation (a := a) (H₀ := H₀) hc hw.1 ht hM hz hz')
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun l _ => cut_leaf_variation hN ht hZ hu hM hz hz' l
  intro x hx y hy
  have he (z) : ∑ s, g s z = ∑ l, cutLeafSource γ a U H₀ N t l z :=
    hr (fun l => f l z)
  simp_rw [← he]
  rw [intervalIntegral.integral_finsetSum (f := g) (fun s _ => (hg s).intervalIntegrable),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => (hp s).2.2 x hx y hy

end Glass
