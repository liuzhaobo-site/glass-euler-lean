import Paper.Sections.StrongGrid
import Paper.Sections.SmoothRuns

/-! §9.3. A fixed point on the prescribed grid gives a strong trial
with one test-dependent bound uniform over all discretizations. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {H₀ φ : ℝ → ℝ}

private theorem zero_unit_test (H : ℝ) : UnitTest 1 H (0 : Test) := by
  refine ⟨⟨contDiff_zero_fun,HasCompactSupport.zero,by simp⟩,?_,?_⟩
  · intro z
    simp
  intro z
  change ‖fderiv ℝ (fun _ : ℝ × ℝ => (0:ℝ)) z‖ ≤ 1
  simp

private theorem weak_scale (U : Path) (E Q : State → ℝ) (H r : ℝ) (ψ : Test) :
    weak 1 H U E Q (r • ψ) = r * weak 1 H U E Q ψ := by
  unfold weak
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [fderiv_const_smul_field]
  simp only [Pi.smul_apply,smul_apply,smul_eq_mul]
  ring

private theorem weak_coordinate {A B : ℝ} {U : Path}
    (h : ∀ ψ : Fin 3 → Test, (∀ j, UnitTest 1 H (ψ j)) →
      A + |∑ j, weak 1 H U (fun u => u j) (fun u => -(flux γ u j)) (ψ j)| ≤ B)
    (i : Fin 3) (ψ : Test) (hψ : UnitTest 1 H ψ) :
    A + |weak 1 H U (fun u => u i) (fun u => -(flux γ u i)) ψ| ≤ B := by
  let f : Fin 3 → Test := fun j => if j = i then ψ else 0
  have hf (j : Fin 3) : UnitTest 1 H (f j) := by
    unfold f
    split
    · exact hψ
    exact zero_unit_test H
  have he := h f hf
  rw [Finset.sum_eq_single i] at he
  · simpa only [f,ite_true] using he
  · intro j _ hj
    simp only [f,ite_eq_right hj]
    simpa using weak_scale U (fun u => u j) (fun u => -(flux γ u j)) H 0 ψ
  · simp

local instance gridTrialMeasure : MeasurableSpace GasMatrix := borel GasMatrix
local instance gridTrialBorel : BorelSpace GasMatrix := ⟨rfl⟩

theorem grid_strong_trial_of_motion (hg : 1 < γ) (hH : 512 ≤ H)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) :
    ∃ ε c₁ K D : ℝ, ∃ G : Test → ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < K ∧ 0 < D ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁, ∀ n : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))},
      F.Valid γ (reference γ) c b → F.Seeded J z tag → F.update J c b = z →
      GridMotion γ H₀ φ J tag W F →
      StrongTrial γ H (11*b) D K (trialError c b n N) G (reference γ) F.U := by
  have hH' : 0 ≤ H := by linarith
  obtain ⟨ε,c₁,K,hε,hc₁,hK,hgrid⟩ := strong_grid hg hH hc hφ
  obtain ⟨δ,D,hδ,hD,hsys⟩ := run_system hg hH'
  obtain ⟨α,hα,hac⟩ := run_matrix_ac hg hH'
  obtain ⟨β,hβ,hsmooth⟩ := balance_smooth hg hH'
  have hex (ψ : Test) : ∃ d : ℝ, 0 < d ∧ (IsTest 1 H ψ → UnitTest 1 H (d⁻¹ • ψ)) := by
    by_cases hp : IsTest 1 H ψ
    · obtain ⟨d,hd,hu⟩ := unit_test_scale hp.toC1
      exact ⟨d,hd,fun _ => hu⟩
    exact ⟨1,one_pos,fun h => (hp h).elim⟩
  choose d hd hu using hex
  refine ⟨min (min ε δ) (min α (min β (1/11))),min c₁ 1,K,D,
    fun ψ => d ψ * K,by positivity,by positivity,hK,hD,?_⟩
  intro b hb c hcb n
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb.2
  obtain ⟨hbε,hbδ⟩ := le_min_iff.mp h₁
  obtain ⟨hbα,h₃⟩ := le_min_iff.mp h₂
  obtain ⟨hbβ,hb'⟩ := le_min_iff.mp h₃
  obtain ⟨hc',hc₀⟩ := le_min_iff.mp hcb.2
  have hsmall : c ∈ Ioc (0:ℝ) 1 := ⟨hcb.1,hc₀⟩
  filter_upwards [hgrid b ⟨hb.1,hbε⟩ c ⟨hcb.1,hc'⟩ n] with N hN
  intro κ ν _ _ L J tag F W z hv hs hf hm
  obtain ⟨hi,hpair⟩ := hN hv hs hf hm
  obtain ⟨r,i,y,O,S,w,h,_,_,_,_,ho,hvel,hgen,_⟩ := hm
  have hsign := fun t ht =>
    And.intro (fun l => le_trans (by norm_num : (0:ℝ) ≤ 1/2) ((hvel t ht).1 l).1) (hvel t ht).2
  obtain ⟨sys,sign⟩ := hsys b ⟨hb.1,hbδ⟩ c hsmall hv hsign
  have hplan := h.mesh.plan (F.fixed z hs.initial hf).1
  obtain ⟨ha,hd',hk⟩ := hsmooth b ⟨hb.1,hbβ⟩ c hsmall hv hplan
  have hmix := MeshGenerators.local_mix hg hc hv.motion hgen ha hd' hk
  have hvar := hmix.variation (fun t ht l => (sys.density t ht l).2.2)
    (fun t ht l => (sys.density t ht l).2.1)
  obtain ⟨⟨_,hl⟩,ha'⟩ := hac b ⟨hb.1,hbα⟩ c hsmall hv hsign hvar
  have huc := hv.motion.state_continuous hg hl
  obtain ⟨hm',_,hΦ⟩ := hv.motion.run_integrable hg hH'
    (fun l => (ho.vel l).aestronglyMeasurable) (fun l => (ho.field l).aestronglyMeasurable)
    huc hi.norm
  have h₀ := (hv.init.bounds ⟨hb.1.le,by linarith only [hb']⟩ hc₀).2
  norm_num at h₀
  have hV := h₀.trans (show 11*b ≤ 1 by linarith only [hb'])
  have hη : 0 ≤ trialError c b n N := by unfold trialError; positivity
  have hle := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le hV) hη
  have hh (j : Fin 3) (ψ : Test) (hψ : UnitTest 1 H ψ) :=
    (weak_coordinate hpair j ψ hψ).trans hle
  refine ⟨hm',?_,Labels (Fin L) κ ν,inferInstance,F.A,bandsQ F.a F.d F.k,F.v,F.R,
    sys,sign,Eventually.of_forall ha',hΦ,hi.norm,?_⟩
  · intro j ψ hψ
    have he := (le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _)).trans
      (hh j _ (hu ψ hψ))
    rw [weak_scale,abs_mul,abs_of_pos (inv_pos.mpr (hd ψ)),inv_mul_le_iff₀ (hd ψ)] at he
    exact he.trans_eq (mul_assoc _ _ _).symm
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hh 0 _ (zero_unit_test H))

end Glass
