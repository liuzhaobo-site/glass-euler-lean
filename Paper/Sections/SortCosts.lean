import Paper.Sections.SortedRaw
import Paper.Sections.DyadicCosts
import Paper.Sections.GapOrder

/-! §9.1, (9.2). Write the triangular sum in the original labels using
strict order of the initial centres. A tied pair contributes zero throughout
the slab, even at the endpoints. Only the active time set of a cell is
needed when transporting its maximum. -/
noncomputable section
open Set Real Filter
namespace Glass.LeafTable

variable {H γ c b w t : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ}

theorem tied_deriv (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (ht : t * √w ≤ 1/2) {Y : Fin L → ℝ} (hy : Monotone Y) {i j : Fin L}
    (he : Y i = Y j) : deriv (fun s => groupWeight H₀ w Y s i j) t = 0 := by
  have hn : |Y j - Y i| < 2*w^5 := by
    rw [he,sub_self,abs_zero]
    have := hw.1
    positivity
  have h1 : groupWeight H₀ w Y t i j = 1 := by
    rw [groupWeight_near_eq hc hw ht hy hn]
    simp [groupWeight,cutArray]
  have hm : IsLocalMax (fun s => groupWeight H₀ w Y s i j) t := by
    refine Eventually.of_forall fun s => le_trans ?_ h1.ge
    unfold groupWeight cutArray
    split
    · exact le_rfl
    exact (cutWeight_range hc _ _ _).2
  exact hm.deriv_eq_zero

theorem bandCost_original (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (ht : t * √w ≤ 1/2) (φ : ℝ → ℝ) (y : ℝ) (a : TrialBand (Fin L) .a H)
    (Z : Fin L → ℝ) (σ : Equiv.Perm (Fin L)) (hz : Monotone (Z ∘ σ))
    (ha : ∀ i, a.X i 0 = Z (σ i)) :
    bandCost a H₀ φ w y t = ∑ i, ∑ j, if Z i < Z j then
      a.m (σ.symm i) t * a.m (σ.symm j) t *
        |deriv (fun s => cutArray H₀ w (orderFreeGap Z) s i j) t| *
        φ ((a.X (σ.symm i) t - y)/w) else 0 := by
  let f := fun i j => if Z i < Z j then
    a.m (σ.symm i) t * a.m (σ.symm j) t *
      |deriv (fun s => cutArray H₀ w (orderFreeGap Z) s i j) t| *
      φ ((a.X (σ.symm i) t - y)/w) else 0
  have hs : (∑ i, ∑ j, f (σ i) (σ j)) = ∑ i, ∑ j, f i j := by
    simp_rw [Equiv.sum_comp σ]
    exact Equiv.sum_comp σ (fun i => ∑ j, f i j)
  refine Eq.trans ?_ hs
  unfold bandCost cellCostDensity
  have hZ : (fun i => a.X i 0) = Z ∘ σ := funext ha
  rw [hZ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [f,Equiv.symm_apply_apply,orderFreeWeight_eq_groupWeight H₀ w _ Z σ hz]
  by_cases h : i < j
  · rcases (show Z (σ i) ≤ Z (σ j) from hz h.le).eq_or_lt with he|he
    · rw [ite_eq_left h,ite_eq_right (not_lt.mpr he.ge),tied_deriv hc hw ht hz he]
      simp
    · rw [ite_eq_left h,ite_eq_left he]
  · have h' : ¬ Z (σ i) < Z (σ j) := not_lt.mpr (hz (not_lt.mp h))
    rw [ite_eq_right h,ite_eq_right h']

theorem cellCost_congr {j : ℕ} {y : ℝ} {D E A B : ℝ → ℝ}
    (hd : EqOn D E (Icc 0 H)) (ha : EqOn A B (Icc 0 H)) :
    cellCost j H y w (fun _ : Unit => D) (fun _ => A) () =
      cellCost j H y w (fun _ : Unit => E) (fun _ => B) () := by
  have he : chargeTimes j H y w D = chargeTimes j H y w E := by
    by_cases hj : j = 0
    · simp [chargeTimes,hj]
    ext s
    simp only [chargeTimes,ite_eq_right hj,mem_ofPred_eq]
    exact and_congr_right fun hs => by rw [hd hs]
  have hs : chargeTimes j H y w E ⊆ Icc 0 H := by
    unfold chargeTimes
    split
    · exact Subset.rfl
    · exact fun _ h => h.1
  rw [cellCost,cellCost,he,(ha.mono hs).image_eq]

variable {κ : Type} [Fintype κ] {e : DyadicLabel N n ↪ κ}
  {σ ρ : Order H N n} {F G : Run H N n κ} {x : Domain H c b N n}
  {h : x ∈ chamber σ} {k : x ∈ chamber ρ}

theorem costs_eq (hc : IsCutProfile H₀) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hH : H * √(meshWidth 0 N) ≤ 1/2)
    (hf : Raw γ e σ F (⟨x,h⟩ : Branch c b σ)) (hg : Raw γ e ρ G (⟨x,k⟩ : Branch c b ρ))
    (ha : ∀ l, EqOn (F.a.X (σ.symm l)) (G.a.X (ρ.symm l)) (Icc 0 H))
    (hm : ∀ l, EqOn (F.a.m (σ.symm l)) (G.a.m (ρ.symm l)) (Icc 0 H))
    (hd : ∀ a, EqOn (F.d.X (e a)) (G.d.X (e a)) (Icc 0 H)) :
    costs H₀ φ e F x.1.val = costs H₀ φ e G x.1.val := by
  funext j u
  cases j with
  | zero => rfl
  | succ j =>
    by_cases hj : j < n+1
    · let i : Fin (n+1) := ⟨j,hj⟩
      rw [costs_succ i u,costs_succ i u]
      apply cellCost_congr (hd (DyadicLabel.ofCell i u))
      intro s hs
      have ht := (mul_le_mul_of_nonneg_right hs.2 (sqrt_nonneg (meshWidth 0 N))).trans hH
      rw [bandCost_original hc hw ht φ _ F.a x.2.val.1.1 σ h hf.pos,
        bandCost_original hc hw ht φ _ G.a x.2.val.1.1 ρ k hg.pos]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
      rw [hm l hs,hm r hs,ha l hs]
    · rw [costs_after (show n+1 < j+1 by omega),costs_after (show n+1 < j+1 by omega)]

theorem costTable_eq (hc : IsCutProfile H₀) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hH : H * √(meshWidth 0 N) ≤ 1/2)
    (hf : Raw γ e σ F (⟨x,h⟩ : Branch c b σ)) (hg : Raw γ e ρ G (⟨x,k⟩ : Branch c b ρ))
    (ha : ∀ l, EqOn (F.a.X (σ.symm l)) (G.a.X (ρ.symm l)) (Icc 0 H))
    (hm : ∀ l, EqOn (F.a.m (σ.symm l)) (G.a.m (ρ.symm l)) (Icc 0 H))
    (hd : ∀ a, EqOn (F.d.X (e a)) (G.d.X (e a)) (Icc 0 H)) :
    costTable H₀ φ e F x.1.val = costTable H₀ φ e G x.1.val :=
  funext fun j => congrFun (costs_eq hc hw hH hf hg ha hm hd) j.val

end Glass.LeafTable
