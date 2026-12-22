import Next.PrefixReverse
import Next.PrefixIntegrable
import Next.SnapshotRules

/-! Close the positive-mass bootstrap with room to spare. -/
open Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H r δ C K D : ℝ} {H₀ φ : ℝ → ℝ}

theorem RowRange.prefix_bound (hr : RowRange γ r δ C K D) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hH : 512 ≤ H) :
    ∃ η : ℝ, 0 < η ∧ ∀ c ∈ Ioc (0:ℝ) 1, ∀ b ∈ Ioc (0:ℝ) η,
      ∀ {N n : ℕ} (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hN : 0 < N),
      meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)) →
      ∀ (σ : Order H N n) (p : Branch c b σ) (t : ℝ), t ∈ Icc 0 H →
      ∀ u : ℝ → EState H N n, u 0 = initialState γ σ p →
      AbsolutelyContinuousOnInterval u 0 t →
      (∀ s ∈ Icc 0 t, u s ∈ massRegion γ (4*H) (44*b) r H N n) →
      PrefixSteps (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ
        (actualBook γ H₀ φ c b σ hN)))) p u t →
      positiveTotal (u t).2.1 ≤ 22*b := by
  obtain ⟨θ,J,hθ,hδ,hJ,hsolve⟩ := hr.snapshot_rules hg hc hφ
  let h := stateMatrix γ (reference γ) 0 0
  have hh : 0 < h := Real.exp_pos _
  have hpos : 0 < H := by linarith
  let A := spendCoeff h J
  have hA : 0 < A := by unfold A spendCoeff; positivity
  refine ⟨min 1 (min (θ/44) (1/(528*A))),by positivity,?_⟩
  intro c h₁ b hb N n hw hN hf σ p t ht u h₀ ha hm hs
  obtain ⟨hb₁,hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp hb'
  have hbpos := hb.1
  have hB : 44*b ≤ θ := by linarith
  have hsmall : 24 * A * (11*b) < 1 := by
    have he := (le_div_iff₀ (by positivity : 0 < 528*A)).mp h₃
    linarith
  have hstart := initial_total (γ := γ) ⟨hbpos.le,hb₁⟩ h₁.2 p
  obtain ⟨L,hL⟩ := hr.actual_arrays (hw := hw) (c := c) (b := b) (M := 4*H)
    hg hc hφ hf (hB.trans hδ) σ
  have hi := hL.prefix_integrable hr.toSliceRange hc hφ hf (hB.trans hδ) hpos hN p ht hm
  have htotal := prefix_total_of_rules hr.toSpeedRange hg hc hφ hH (hB.trans hδ) hbpos.le
    ht h₀ ha hm hs (by positivity : 0 < 11*b) hh hJ.le hsmall hstart hpos hi
  rw [show (22:ℝ)*b = 2*(11*b) by ring]
  apply htotal
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
  have hx := hm s hs'
  let j := batchOf hpos hw.1 s
  let P := pattern H₀ (meshWidth 0 N) (leftStart σ p) s
  exact Filter.Eventually.of_forall fun x => hsolve hw hN hf j P p (u (launchTime j)) s
    (Icc_subset_Icc_right ht.2 hs') (u s) (le_trans hx.2.1 hB) hx.2.2 x

theorem prefix_construction : PrefixConstruction := by
  intro γ hg r δ C K D hr H₀ φ hc hφ
  obtain ⟨η,hη,hb⟩ := hr.prefix_bound hg hc hφ (le_refl (512:ℝ))
  refine ⟨512,1,le_rfl,one_pos,?_⟩
  intro c h₁
  refine ⟨η,hη,?_⟩
  intro b h₂ n
  filter_upwards [TrialLabels.eventually_fine 512 n] with N hf
  intro hw hN σ p t ht u h₀ ha hm hs
  exact (hb c h₁ b h₂ hw hN hf.2.2 σ p t ht u h₀ ha hm hs).trans_lt
    (by linarith only [h₂.1])

theorem evolution_construction : EvolutionConstruction :=
  evolution_of_prefix prefix_construction

theorem reverse_target : ReverseTarget :=
  reverse_of_evolution evolution_construction

end Glass.LeafTable
