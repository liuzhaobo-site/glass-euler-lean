import Paper.Sections.GeneratorBound
import Paper.Sections.Inverse
import Paper.Sections.Mixing

/-! §7.3. The signs of the three ordered family brackets persist on
a common closed mass interval around zero. -/
noncomputable section
open Set Filter
open scoped Matrix.Norms.Operator Topology
namespace Glass

def bracketThird (U V : GasMatrix) : ℝ := gasBracket U V 0 1

theorem bracket_third_generator (γ r s t r' s' t' : ℝ) :
    gasBracket (gasGenerator γ r s t) (gasGenerator γ r' s' t') =
    triLie 0 (bracketThird (gasGenerator γ r s t) (gasGenerator γ r' s' t')) 0 := by
  unfold bracketThird gasGenerator
  rw [triLie_bracket]
  rfl

theorem bracket_third_fields (γ x y : ℝ) :
    let A := shockField γ (-1) x
    let D := shockField γ 1 y
    let K := gasGenerator γ 0 (-1) 0
    gasBracket A D = triLie 0 (bracketThird A D) 0 ∧
    gasBracket A K = triLie 0 (bracketThird A K) 0 ∧
    gasBracket K D = triLie 0 (bracketThird K D) 0 :=
  ⟨bracket_third_generator .., bracket_third_generator .., bracket_third_generator ..⟩

theorem bracketThird_continuous {X : Type*} [TopologicalSpace X] {U V : X → GasMatrix}
    (hU : Continuous U) (hV : Continuous V) : Continuous (fun x => bracketThird (U x) (V x)) := by
  let L : GasMatrix →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M 0 1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  exact L.continuous.comp ((hU.mul hV).sub (hV.mul hU))

private theorem bracket_near {f : ℝ × ℝ → ℝ} {a b : ℝ} (hc : Continuous f)
    (h : f (0,0) ∈ Ioo a b) :
    ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), f z ∈ Icc a b :=
  (hc.continuousAt.eventually (Ioo_mem_nhds h.1 h.2)).mono fun _ hz => Ioo_subset_Icc_self hz

theorem bracket_band {γ : ℝ} (hg : 1 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
      let A := shockField γ (-1) x
      let D := shockField γ 1 y
      let K := gasGenerator γ 0 (-1) 0;
      -bracketThird A D ∈ Icc (alpha γ) (3*alpha γ) ∧
      -bracketThird A K ∈ Icc (beta γ/2) (2*beta γ) ∧
      bracketThird K D ∈ Icc (beta γ/2) (2*beta γ) := by
  let A := fun z : ℝ × ℝ => shockField γ (-1) z.1
  let D := fun z : ℝ × ℝ => shockField γ 1 z.2
  let K := fun _ : ℝ × ℝ => gasGenerator γ 0 (-1) 0
  have hA : Continuous A := (shockField_smooth hg (-1)).continuous.comp continuous_fst
  have hD : Continuous D := (shockField_smooth hg 1).continuous.comp continuous_snd
  have hK : Continuous K := continuous_const
  have ha := (alpha_bounds hg).1
  have hb := beta_pos hg
  have h₁ := bracket_near (a := alpha γ) (b := 3*alpha γ)
    (bracketThird_continuous hA hD).neg (by
      change -gasBracket (shockField γ (-1) 0) (shockField γ 1 0) 0 1 ∈ _
      rw [(generator_zero hg).1,(generator_zero hg).2,(mixing_basic γ).1]
      change -(-2 * alpha γ) ∈ _
      constructor <;> linarith)
  have h₂ := bracket_near (a := beta γ/2) (b := 2*beta γ)
    (bracketThird_continuous hA hK).neg (by
      change -gasBracket (shockField γ (-1) 0) (gasGenerator γ 0 (-1) 0) 0 1 ∈ _
      rw [(generator_zero hg).1,(mixing_basic γ).2.1]
      change -(-beta γ) ∈ _
      constructor <;> linarith)
  have h₃ := bracket_near (a := beta γ/2) (b := 2*beta γ)
    (bracketThird_continuous hK hD) (by
      change gasBracket (gasGenerator γ 0 (-1) 0) (shockField γ 1 0) 0 1 ∈ _
      rw [(generator_zero hg).2,(mixing_basic γ).2.2]
      change beta γ ∈ _
      constructor <;> linarith)
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h₁.and (h₂.and h₃))
  refine ⟨δ,hδ,fun x y hx hy => hs (a := (x,y)) ?_⟩
  simpa only [Metric.mem_closedBall,Prod.dist_eq,Real.dist_eq,sub_zero] using max_le hx hy

end Glass
