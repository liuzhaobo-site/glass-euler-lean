import Paper.Sections.TrialBound
import Paper.Sections.RelativeFlux

/-! §8.1–2. Close the strict acoustic speed bands around a normalized
base state. The sign σ below is the negative of the family sign ε. -/
open Set Metric Real Filter
open scoped Matrix.Norms.Operator Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H J : ℝ} {p : State}

theorem speed_band_close (hg : 1 < γ) (hp : Physical γ p)
    (hn : acousticC γ (log (pressure γ p)) (entropy γ p) = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : State, Physical γ u → ‖u-p‖ ≤ r →
      ∀ m e σ : ℝ, |m| ≤ r → |e| ≤ r → (σ = -1 ∨ σ = 1) →
      |σ * acousticC γ (log (pressure γ u)) (entropy γ u) *
        chi γ (σ*m) * exp (-e) - σ| < 1/2 := by
  have hphys : {u | Physical γ u} ∈ 𝓝 p := (physical_open hg).mem_nhds hp
  have hq := ((pressure_smooth γ).continuousOn.continuousAt hphys).log hp.2.ne'
  have hs := (entropy_smooth hg).continuousOn.continuousAt hphys
  let c := fun u => acousticC γ (log (pressure γ u)) (entropy γ u)
  have hc : ContinuousAt c p := by
    unfold c acousticC cOut
    exact continuousAt_const.mul
      ((continuousAt_const.mul (continuousAt_const.add hq)).sub (hs.div_const _)).rexp
  have hχ : Continuous (chi γ) := by unfold chi; fun_prop
  let F := fun z : State × ℝ × ℝ => |c z.1 * chi γ z.2.1 * exp (-z.2.2) - 1|
  have hfst : ContinuousAt (fun z : State × ℝ × ℝ => c z.1) (p,0,0) :=
    hc.comp (f := Prod.fst) (x := (p,(0:ℝ),(0:ℝ))) continuousAt_fst
  have hF : ContinuousAt F (p,0,0) := by
    unfold F
    exact (((hfst.mul (hχ.comp continuous_snd.fst).continuousAt).mul
      continuous_snd.snd.neg.rexp.continuousAt).sub continuousAt_const).abs
  have h₀ : F (p,0,0) < 1/2 := by norm_num [F,c,hn]
  obtain ⟨r,hr,hrF⟩ := nhds_basis_closedBall.mem_iff.mp (hF.eventually (gt_mem_nhds h₀))
  refine ⟨r,hr,?_⟩
  intro u _ hu m e σ hm he hσ
  have hsign : |σ| = 1 := by rcases hσ with rfl|rfl <;> norm_num
  have hz : (u,σ*m,e) ∈ closedBall (p,(0:ℝ),(0:ℝ)) r := by
    rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq,dist_eq_norm,Real.dist_eq,Real.dist_eq,
      sub_zero,sub_zero,abs_mul,hsign,one_mul]
    exact max_le hu (max_le hm he)
  have h := hrF hz
  rw [mul_assoc σ, mul_assoc σ, ← mul_sub_one, abs_mul, hsign, one_mul]
  exact h

/-- A general O(V) bound on the transverse correction is sufficient.
The threshold is independent of time, location, mass and label set. -/
theorem trial_speed_band_scaled (hg : 1 < γ) (hp : Physical γ p)
    (hn : acousticC γ (log (pressure γ p)) (entropy γ p) = 1)
    (hH : 0 ≤ H) (J B : ℝ) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Icc (0:ℝ) δ,
    ∀ {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ}
        {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}, TrialSystem γ H V J p U A q c R →
    ∀ t ∈ Icc 0 H, ∀ x m e σ : ℝ, |m| ≤ 2*V → |e| ≤ B*V → (σ = -1 ∨ σ = 1) →
      |σ * acousticC γ (log (pressure γ (U t x))) (entropy γ (U t x)) *
        chi γ (σ*m) * exp (-e) - σ| < 1/2 := by
  obtain ⟨r,hr,hclose⟩ := speed_band_close hg hp hn
  obtain ⟨d,C,hd,hC,hsize⟩ := trialBound (J := J) hg hp hH
  refine ⟨min d (min (r/C) (min (r/2) (r/B))), by positivity, ?_⟩
  intro V hv ι inst U A q c R sys t ht x m e σ hm he hσ
  have h := hv.2
  simp only [le_min_iff] at h
  obtain ⟨a,ha,hu,_⟩ := (hsize V ⟨hv.1,h.1⟩ sys t ht).2.1
  apply hclose (U t x) (sys.physical t ht x) _ m e σ _ _ hσ
  · exact (hu x).trans (ha.2.trans (by rw [mul_comm]; exact (le_div_iff₀ hC).mp h.2.1))
  · exact hm.trans (by rw [mul_comm]; exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp h.2.2.1)
  · exact he.trans (by rw [mul_comm]; exact (le_div_iff₀ hB).mp h.2.2.2)

theorem trial_speed_band (hg : 1 < γ) (hp : Physical γ p)
    (hn : acousticC γ (log (pressure γ p)) (entropy γ p) = 1) (hH : 0 ≤ H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Icc (0:ℝ) δ,
    ∀ {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ}
        {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}, TrialSystem γ H V J p U A q c R →
    ∀ t ∈ Icc 0 H, ∀ x m e σ : ℝ, m ∈ Icc 0 (2*V) → |e| ≤ 2*V → (σ = -1 ∨ σ = 1) →
      |σ * acousticC γ (log (pressure γ (U t x))) (entropy γ (U t x)) *
        chi γ (σ*m) * exp (-e) - σ| < 1/2 := by
  obtain ⟨δ,hδ,h⟩ := trial_speed_band_scaled hg hp hn hH J 2 (by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro V hv ι inst U A q c R sys t ht x m e σ hm he hσ
  exact h V hv sys t ht x m e σ (by rw [abs_of_nonneg hm.1]; exact hm.2) he hσ

end Glass
