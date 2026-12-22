import Paper.Sections.BandCost

/-! §9.1. A single cell costs at most a constant times the square
root of the mesh width, including when its charging window is empty. -/
open Set Real
namespace Glass

variable {H₀ φ : ℝ → ℝ}

theorem bandCost_single (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {H : ℝ} {L : ℕ} {w y : ℝ} {j : ℕ}
      (a : TrialBand (Fin L) .a H) (Y : ℝ → ℝ), 0 ≤ H → 0 < w → a.total H ≤ 1 →
    cellCost j H y w (fun _ : Unit => Y) (fun _ => bandCost a H₀ φ w y) () ≤ K*√w := by
  obtain ⟨B,hB,hcut⟩ := cutWeight_bounds hc
  have hcomp : HasCompactSupport φ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hφ.support.trans Ioo_subset_Icc_self)
  obtain ⟨D,hD⟩ := hcomp.exists_bound_of_continuous hφ.smooth.continuous
  let R := max 1 D
  have hR : 0 < R := one_pos.trans_le (le_max_left _ _)
  refine ⟨B*R,by positivity,?_⟩
  intro H L w y j a Y hH hw hm
  have hs := sqrt_pos.mpr hw
  have hb : ∀ t ∈ Icc 0 H, bandCost a H₀ φ w y t ≤ B/√w * R := by
    intro t ht
    have hpos (l) := a.pos l t ht
    have hsum : (∑ l, a.m l t) ≤ 1 :=
      (Finset.sum_le_sum fun l _ => (a.running (right_mem_Icc.mpr hH) l).2 t ht).trans hm
    have hsq : (∑ l, a.m l t)^2 ≤ 1 := by
      exact pow_le_one₀ (Finset.sum_nonneg fun l _ => hpos l) hsum
    let g := orderedGap (fun i => a.X i 0)
    unfold bandCost
    rw [sample_eq_density H₀ φ y w t (fun _ : Unit => fun s i => a.m i s)
      (fun _ => fun s i => a.X i s) (fun _ => g) ()]
    calc
      _ ≤ ∑ i, ∑ k, a.m i t * a.m k t * (B/√w) * R := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        have hp := mul_nonneg (hpos i) (hpos k)
        unfold samplePair
        split
        · have hF (x : ℝ) : φ x ≤ R := (le_abs_self _).trans ((hD x).trans (le_max_right _ _))
          exact mul_le_mul (mul_le_mul_of_nonneg_left ((hcut w hw (g i k)).1 t) hp)
            (hF _) (hφ.nonneg _) (mul_nonneg hp (by positivity))
        exact mul_nonneg (mul_nonneg hp (by positivity)) hR.le
      _ = (∑ l, a.m l t)^2 * (B/√w) * R := by
        simp only [sq,← Finset.sum_mul,← Finset.mul_sum]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_of_le_one_left (by positivity) hsq
  unfold cellCost
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sSup_le ?_
    (by positivity : 0 ≤ B/√w*R)) hw.le) ?_
  · rintro _ ⟨t,ht,rfl⟩
    apply hb t
    unfold chargeTimes at ht
    split at ht
    · exact ht
    exact ht.1
  apply le_of_eq
  field_simp
  rw [sq_sqrt hw.le]

end Glass
