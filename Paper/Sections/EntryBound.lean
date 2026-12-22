import Paper.Sections.EntryCost
import Paper.Sections.Schedule

/-! (9.2) to (9.3). The entry hypothesis is local to active pairs.
The maximizing time can differ from cell to cell. -/
noncomputable section
open Set Real Finset
namespace Glass
variable {H₀ φ : ℝ → ℝ}

theorem sample_eq_density {ι : Type*} [Fintype ι] [LinearOrder ι] {T : Type*}
    (H₀ φ : ℝ → ℝ) (y w t : ℝ) (m X : T → ℝ → ι → ℝ) (g : T → ι → ι → ℝ) (z : T) :
    cellCostDensity m X (fun u => cutArray H₀ w (g u)) φ y w z t =
    ∑ i, ∑ j, samplePair H₀ φ w (g z) (fun l s => X z s l) (fun l s => m z s l) y t i j := by
  unfold cellCostDensity
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : i < j
  · simp only [samplePair,ite_eq_left he,cutArray,ite_eq_right he.ne]
  simp only [samplePair,ite_eq_right he]

theorem entry_cost (hc : IsCutProfile H₀) (hf : IsLeafKernel φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ H : ℝ, 0 ≤ H → ∀ j : ℕ,
    ∀ {ι κ G : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [Fintype G] [DecidableEq G]
      (y : κ → ℝ), (∀ i k, i ≠ k → w ≤ |y i - y k|) →
    ∀ (X m : ℝ → ι → ℝ) (gap : ι → ι → ℝ) (g : ι → G) (B : ι → ℝ) (Y : κ → ℝ → ℝ),
    (∀ i, LipschitzOnWith 2 (fun t => X t i) (Icc 0 H)) → (∀ i, 0 ≤ B i) →
    (∀ i, ContinuousOn (fun t => m t i) (Icc 0 H)) →
    (∀ k, ContinuousOn (Y k) (Icc 0 H)) → (∀ k, StrictAntiOn (Y k) (Icc 0 H)) →
    (∀ k, y k-w ∈ Icc (Y k H) (Y k 0)) →
    (∀ k t, t ∈ chargeTimes j H (y k) w (Y k) → ∀ i l,
      samplePair H₀ φ w gap (fun r u => X u r) (fun r u => m u r) (y k) t i l ≠ 0 →
      g i = g l ∧ m t i ∈ Icc 0 (B i) ∧ m t l ∈ Icc 0 (B l)) →
    (∑ k, cellCost j H (y k) w (fun _ : Unit => Y k)
       (cellCostDensity (fun _ => m) (fun _ => X) (fun _ => cutArray H₀ w gap) φ (y k) w) ()) ≤
      C * ∑ u, (entryMass g B u)^2 := by
  obtain ⟨C,hC,h⟩ := entry_sample hc hf
  refine ⟨C,hC,?_⟩
  intro w hw hw' H hH j ι κ G i₁ i₂ i₃ i₄ i₅ y hy X m gap g B Y hX hB hm hY hd hb hactive
  let F (k : κ) := cellCostDensity (fun _ : Unit => m) (fun _ => X)
    (fun _ => cutArray H₀ w gap) φ (y k) w
  have cont {f : ℝ → ℝ} (hf' : ContinuousOn f (Icc 0 H)) :
      ContinuousOn (fun z : Unit × ℝ => f z.2) (univ ×ˢ Icc 0 H) :=
    hf'.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hdens (k : κ) : ContinuousOn (Function.uncurry (F k)) (univ ×ˢ Icc 0 H) := by
    apply cell_density_continuous (m := fun _ => m) (X := fun _ => X)
      (p := fun _ => cutArray H₀ w gap)
    · exact fun i => cont (hm i)
    · exact fun i => cont (hX i).continuousOn
    · exact fun i l => (cut_deriv_joint (g := fun _ : Unit => gap)
        hc (fun _ _ => continuous_const) w i l).continuousOn
    exact hf.smooth.continuous
  choose T ht he _ using fun k => (cellCost_max j hH hw (Y := fun _ => Y k)
    (cont (hY k)) (fun _ => hd k) (fun _ => hb k) (hdens k)).2 ()
  have hT (k : κ) : T k ∈ Icc 0 H := by
    have hu := ht k
    unfold chargeTimes at hu
    split at hu
    · exact hu
    · exact hu.1
  apply le_trans _ (h w hw hw' H y hy (fun i t => X t i) (fun i t => m t i)
    gap g B T hX hB hT (fun k => hactive k _ (ht k)))
  apply le_of_eq
  refine sum_congr rfl fun k _ => ?_
  exact (he k).trans (congrArg (w * ·)
    (sample_eq_density H₀ φ (y k) w (T k) (fun _ => m) (fun _ => X) (fun _ => gap) ()))

end Glass

