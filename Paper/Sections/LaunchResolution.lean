import Paper.Sections.PrincipalCount
import Paper.Sections.MeshSchedule
import Paper.Sections.LaunchFar

/-! §8.1. The resolution needed to normalize launch weights is uniform
over the trials of any fixed generation depth. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

theorem schedule_resolution (hH : 0 ≤ H) (hc : IsCutProfile H₀)
    (hb : b ∈ Ioc (0:ℝ) 1) (hc' : c ≤ 1) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {φ : ℝ → ℝ} {O S : Finset κ}
      {J : Finset (Fin L)} {y : ν → ℝ} {W : Weights N c b}
      {r : Fin (10*N) ≃ ν} {tag : CellTag (Fin L) N n} {u : Fin (n+1) → Fin (10*N) → κ},
      F.Valid γ (reference γ) c b → MeshSchedule J tag W F r u y O S φ →
      MeshRows γ F H₀ r tag u S → meshWidth 0 N ≤ launchResolution (Fintype.card S) := by
  have hw : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝 0) := by
    simpa [meshWidth] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have hpos : 0 < (1 / (20*(11*(4:ℝ)^n + 1)))^2 := by positivity
  filter_upwards [eventually_gt_atTop 0,hw.eventually (gt_mem_nhds hpos)] with N hN h
  intro κ ν _ _ L F φ O S J y W r tag u hv hm hr
  have hs : S ⊆ Finset.univ.image (Function.uncurry u) := by
    intro k hk
    obtain ⟨j,i,rfl⟩ := hm.cover k hk
    exact Finset.mem_image.mpr ⟨(j,i),Finset.mem_univ _,rfl⟩
  have hcount := (hr.allPass hc hN hm).principal_count hv hH hb hc'
  have hcard : (Fintype.card S : ℝ) ≤ 11 * (4:ℝ)^n := by
    rw [Fintype.card_coe]
    exact le_trans (by exact_mod_cast Finset.card_le_card hs) hcount
  unfold launchResolution
  exact h.le.trans (pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by positivity) (by gcongr)) _)

end Glass
