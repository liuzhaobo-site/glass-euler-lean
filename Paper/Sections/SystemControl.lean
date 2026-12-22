import Paper.Sections.TrialSystem
import Paper.Sections.CrossingRules

/-! Put the column and bracket tests on the actual reconstructed slice.
The mass and velocity assumptions in TrialSystem are only needed on the
prefix under consideration. No restriction on the stationary coefficient J. -/
noncomputable section
open Set Filter Metric Real
open scoped Matrix.Norms.Operator Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {p : State}

theorem state_tri (γ : ℝ) (u : State) :
    ∃ h t s : ℝ, h ≠ 0 ∧ s ≠ 0 ∧ stateMatrix γ u = triGroup h t s :=
  ⟨gasH γ (log (pressure γ u)) (entropy γ u),√γ*u 1,exp (entropy γ u),
    (exp_pos _).ne',(exp_pos _).ne',rfl⟩

theorem system_control (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H) :
    let P := stateMatrix γ p
    let h := P 0 0
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Icc (0:ℝ) δ,
    ∀ {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ}
        {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix} {J : ℝ}, TrialSystem γ H V J p U A q c R →
    ∀ t ∈ Icc 0 H, ColumnControl γ V h (fun x => stateMatrix γ (U t x)) ∧
      ∀ x, stateMatrix γ (U t x) 0 0 ∈ Icc (h/2) (2*h) := by
  intro P h
  have hh : 0 < h := exp_pos _
  have hP := hh.trans_le ((le_abs_self h).trans (gasMatrix_entry_le P 0 0))
  obtain ⟨K,hK,hb⟩ := label_bounds hg
  let C := 8*‖P‖*K
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨r,d,hr,hd,hcol⟩ := column_control hg (log (pressure γ p)) (entropy γ p) hc
  let D := 16*H*‖P‖*K
  have hD : 0 ≤ D := by unfold D; positivity
  have hsmall (k y : ℝ) (hy : 0 < y) : ∀ᶠ V in 𝓝 (0:ℝ), k*V < y :=
    (show Continuous (fun V : ℝ => k*V) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hy))
  have h₀ : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨s,hs,hs'⟩ := nhds_basis_closedBall.mem_iff.mp ((hsmall 2 _ h₀).and
    ((hsmall (2*K) _ h₀).and ((hsmall (8*H*K) _ h₀).and
      ((hsmall D r hr).and (hsmall (D+C) _ (half_pos hh))))))
  refine ⟨min s d,lt_min hs hd,?_⟩
  intro V hv ι inst U A q c R J sys t ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs' (show V ∈ closedBall (0:ℝ) s by
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hv.1]
    exact (le_min_iff.mp hv.2).1)
  obtain ⟨_,hA,hZ⟩ := sys.drift hH hK hv.1 h₁.le (fun M h => (hb M h).1) h₂.le h₃.le t ht
  have he : gasMatrix γ (log (pressure γ p)) 0 (entropy γ p) = P := by
    simp [P,stateMatrix,hp]
  constructor
  · exact hcol (A t) (by rw [he]; exact hA.trans h₄.le) V hv.1 (le_min_iff.mp hv.2).2 _
      (continuous_iff_continuousAt.mpr fun x => (sys.spatial t ht x).continuousAt)
      (fun x => (hZ x).2.1) (fun x => state_tri γ (U t x))
  · intro x
    have e : |stateMatrix γ (U t x) 0 0-h| ≤ h/2 :=
      (gasMatrix_entry_le (stateMatrix γ (U t x)-P) 0 0).trans ((hZ x).2.2.trans h₅.le)
    constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2]

end Glass
