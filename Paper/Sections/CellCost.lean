import Paper.Sections.CellMax
import Paper.Sections.GroupGeometry
import Paper.Sections.LeafShape

/-! Equation (9.2). The maximum is computed either on the entire time
interval or up to the crossing of a moving threshold. -/
noncomputable section
open Set Real
namespace Glass
variable {T ι : Type*} [TopologicalSpace T] [Fintype ι] [LinearOrder ι]
variable {H w y : ℝ} {φ H₀ : ℝ → ℝ} {g : T → ι → ι → ℝ}
  {m X : T → ℝ → ι → ℝ} {Y : T → ℝ → ℝ}

omit [Fintype ι] in
theorem cut_deriv_joint (hc : IsCutProfile H₀)
    (hg : ∀ i j, Continuous (fun z => g z i j)) (w : ℝ) (i j : ι) :
    Continuous (fun z : T × ℝ => deriv (fun s => cutArray H₀ w (g z.1) s i j) z.2) := by
  by_cases he : i = j
  · simp only [cutArray,ite_eq_left he,deriv_const']
    exact continuous_const
  simp only [cutArray,ite_eq_right he,cutWeight_deriv hc]
  exact (((hc.smooth.continuous_deriv (by simp)).comp
    (((continuous_const.sub ((hg i j).comp continuous_fst)).div_const _).sub
      (continuous_snd.div_const _))).neg).div_const _

def chargeTimes (j : ℕ) (H y w : ℝ) (Y : ℝ → ℝ) : Set ℝ :=
  if j = 0 then Icc 0 H else {t ∈ Icc 0 H | y-w ≤ Y t}

def cellCost (j : ℕ) (H y w : ℝ) (Y : T → ℝ → ℝ)
    (F : T → ℝ → ℝ) (z : T) :=
  w * sSup (F z '' chargeTimes j H y w (Y z))

theorem cellCost_max {F : T → ℝ → ℝ} (j : ℕ)
    (hH : 0 ≤ H) (hw : 0 < w)
    (hY : ContinuousOn (Function.uncurry Y) (univ ×ˢ Icc 0 H))
    (hd : ∀ z, StrictAntiOn (Y z) (Icc 0 H))
    (hb : ∀ z, y-w ∈ Icc (Y z H) (Y z 0))
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 H)) :
    Continuous (cellCost j H y w Y F) ∧
    ∀ z, ∃ t ∈ chargeTimes j H y w (Y z), cellCost j H y w Y F z = w * F z t ∧
      ∀ s ∈ chargeTimes j H y w (Y z), w * F z s ≤ cellCost j H y w Y F z := by
  have hu : ∀ z : T, H ∈ Icc (0:ℝ) H := fun _ => right_mem_Icc.mpr hH
  have hm : Continuous (fun z => sSup (F z '' chargeTimes j H y w (Y z))) ∧
      ∀ z, ∃ t ∈ chargeTimes j H y w (Y z),
        sSup (F z '' chargeTimes j H y w (Y z)) = F z t ∧
        ∀ s ∈ chargeTimes j H y w (Y z), F z s ≤ F z t := by
    by_cases hj : j = 0
    · simp only [chargeTimes,ite_eq_left hj]
      exact ⟨cell_max_continuous (u := fun _ => H) hF continuous_const hu,
        cell_max_attains (u := fun _ => H) hF hu⟩
    simp only [chargeTimes,ite_eq_right hj]
    exact cell_max_until_hit (a := fun _ => y-w) hH hY hd continuous_const hb hF
  refine ⟨continuous_const.mul hm.1,?_⟩
  intro z
  obtain ⟨t,ht,he,hs⟩ := hm.2 z
  unfold cellCost
  rw [he]
  exact ⟨t,ht,rfl,fun s h => mul_le_mul_of_nonneg_left (hs s h) hw.le⟩

theorem cell_cost_continuous (j : ℕ) (hH : 0 ≤ H) (hw : 0 < w)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hg : ∀ i j, Continuous (fun z => g z i j))
    (hm : ∀ i, ContinuousOn (fun z : T × ℝ => m z.1 z.2 i) (univ ×ˢ Icc 0 H))
    (hx : ∀ i, ContinuousOn (fun z : T × ℝ => X z.1 z.2 i) (univ ×ˢ Icc 0 H))
    (hY : ContinuousOn (Function.uncurry Y) (univ ×ˢ Icc 0 H))
    (hd : ∀ z, StrictAntiOn (Y z) (Icc 0 H))
    (hb : ∀ z, y-w ∈ Icc (Y z H) (Y z 0)) :
    Continuous (cellCost j H y w Y
      (cellCostDensity m X (fun z => cutArray H₀ w (g z)) φ y w)) :=
  (cellCost_max j hH hw hY hd hb (cell_density_continuous
    (p := fun z => cutArray H₀ w (g z)) y w hm hx
    (fun i k => (cut_deriv_joint hc hg w i k).continuousOn) hφ.smooth.continuous)).1

end Glass

