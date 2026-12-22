import GraphFunds12
import GraphSound12
import Next.UniformAcoustic
noncomputable section
open Real Set Filter MeasureTheory
namespace Glass.Evolution12.Run.Graph
open New12
variable {G : FrontHistory} {γ κ X L δ C S D A V M B : ℝ} {K : Set (ℝ × ℝ × ℝ)}
  {u : Path} {Γ : ℝ → ℝ} {Z : Stops G γ Γ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {r : Run G ι γ X δ C S K m}

/-- Uniform and post-exit acoustic estimates on arbitrary transverse graphs. -/
theorem acoustic (hg : 1 < γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
      {X δ C S M A V B J κ : ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ} {Γ : ℝ → ℝ} {u : Path}
      (r : Run G ι γ X δ C S K m), WaveConstant γ J K → r.Initial J A V M →
      G.Evolves γ δ M B S K (reference γ) u → 0 < κ → Slope G Γ κ → Continuous Γ →
      (∀ x, Γ x ∈ Icc 0 8) → X ≤ 4 → 0 ≤ A → 0 ≤ V → V ≤ 1 →
      let f := fun x => p2 γ (u (Γ x) x) - p2 γ (reference γ)
      (⨆ x ∈ Icc 0 X, ENNReal.ofReal ‖f x‖) + eVariationOn f (Icc 0 X) ≤ ENNReal.ofReal (D*A) ∧
      ((∀ x, 6 ≤ Γ x) →
      (⨆ x ∈ Icc 0 X, ENNReal.ofReal ‖f x‖) + eVariationOn f (Icc 0 X) ≤ ENNReal.ofReal (D*A*V)) := by
  obtain ⟨D,hD,H₀⟩ := uniform_acoustic hg
  obtain ⟨P,hP,H⟩ := SliceFront.channels hg
  refine ⟨max D (20*(P+2)),by positivity,?_⟩
  intro G ι _ _ X δ C S M A V B J κ K m Γ u r hJ hi he hκ h hc ht hX hA hV hv f
  obtain ⟨Z⟩ := stops r hκ h.secants hc
  have hsound : f = acousticSlice γ Z.place (source G Γ) :=
    funext fun x => (graph_sound hg Z he hκ h.secants ht x).symm
  have hz := total_zero hg Z he hκ h.secants ht
  obtain ⟨hs,htot,haux⟩ := graph_budget Z hJ hi
  rw [hsound]
  constructor
  · exact (H₀ Z.place (source G Γ) hA hV hv hs hz htot
      (haux.trans (mul_le_of_le_one_right hA hv))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hA))
  intro hΓ
  obtain ⟨hr,hl⟩ := graph_fresh Z hJ hi he.2.2.2.1 hX hΓ
  have hB : A*V ≤ (P+2)*A*V := by
    linarith only [show 0 ≤ P*A*V by positivity,show 0 ≤ A*V by positivity]
  let g := source G Γ
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hA) hV))
  refine passive_sum Z.place (fun i => ((g i).deltaState γ).1)
    (fun i => ((g i).deltaState γ).2.1) (fun i => (g i).left)
    (fun i => (g i).right) (fun i => (g i).cost P V)
    (C := P+2) (A := A) (V := V) hz (fun i => H hV hv _ (hs i)) ?_
      (hr.trans hB) (hl.trans hB)
  unfold SliceFront.cost g
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left htot (mul_nonneg hP.le hV),haux]

end Glass.Evolution12.Run.Graph
