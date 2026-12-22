import Paper.Sections.Stop

open Set Real MeasureTheory Filter
namespace Glass

theorem stop_restore {γ L c C b₀ a b z D : ℝ} {p : State}
    (hg : 1 < γ) (hp : Physical γ p) (hL : 0 < L)
    (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) (hd : 0 < D)
    (ht : 1/D ≤ unitTime a b)
    (hl : ∀ u v, dist (unitMap a b z u) (unitMap a b z v) ≤ D * dist u v ∧
      dist u v ≤ D * dist (unitMap a b z u) (unitMap a b z v))
    (h : Stop γ L (unitMap a b z p) c C b₀) :
    Stop γ L p (min c (c/D)) (max C (D*C)) b₀ := by
  intro β hβ hβ' j hj hj' f hf
  let d := min c (c/D)
  have h0 : 0 < d := lt_min hc (div_pos hc hd)
  have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hn := lip_near hd (fun u v => (hl u v).1)
    (show 0 < d*j*β^3 by positivity) hf
  have hn' : Near L (unitMap a b z p) (c*j*β^3) (unitMap a b z ∘ f) := by
    refine ⟨hn.1,hn.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [← mul_assoc,← mul_assoc D]
    have hdc := (le_div_iff₀ hd).mp (show d ≤ c/D from min_le_right _ _)
    rw [mul_comm D d]
    gcongr
  obtain ⟨T,hT,hTC,q,hq,U,hu,hB,hi,he,hs⟩ :=
    h β hβ hβ' j hj (hj'.trans (min_le_left _ _)) _ hn'
  let Z := -z/√(a*b)
  let F := unitMap a⁻¹ b⁻¹ Z
  let A := unitTime a⁻¹ b⁻¹
  have hiA := inv_pos.mpr ha
  have hiB := inv_pos.mpr hb
  have hA : 0 < A := sqrt_pos.mpr (div_pos hiA hiB)
  have hA' : A ≤ D := by
    have htm : 0 < unitTime a b := sqrt_pos.mpr (div_pos ha hb)
    rw [one_div,inv_le_comm₀ hd htm] at ht
    rwa [show A = (unitTime a b)⁻¹ by
      unfold A unitTime
      rw [← Real.sqrt_inv]
      congr 1
      field_simp]
  have hl' (u v : State) : dist (F u) (F v) ≤ D * dist u v := by
    have h' := (hl (F u) (F v)).2
    unfold F Z at h' ⊢
    rwa [unit_right_inverse ha hb,unit_right_inverse ha hb] at h'
  have hr : A*T ≤ max C (D*C)*j*L := calc
    A*T ≤ D*(C*j*L) := mul_le_mul hA' hTC hT.le hd.le
    _ = D*C*j*L := by ring
    _ ≤ max C (D*C)*j*L := by gcongr; exact le_max_right _ _
  refine ⟨A*T,mul_pos hA hT,hr,F q,(unit_physical hiA hiB γ Z q).mpr hq,
    unitPath a⁻¹ b⁻¹ Z U,unit_admissible hg hiA hiB Z hu,?_,?_,?_,?_⟩
  · have hh := unit_budget (z := Z) hiA hiB hd hl' (mul_pos hC hβ) hB
    unfold Z at hh ⊢
    rw [unit_inverse ha hb] at hh
    exact budget_mono hh (by rw [← mul_assoc];gcongr;exact le_max_right _ _)
  · filter_upwards [hi] with x hx
    simp only [unitPath,zero_div,hx,Function.comp_apply,Z,unit_inverse ha hb]
  · filter_upwards [he] with x hx
    change F (U (A*T/A) x) = F q
    rw [mul_div_cancel_left₀ _ hA.ne',hx]
    rfl
  · intro t hmem
    have ht' : t/A ∈ Icc 0 T := ⟨div_nonneg hmem.1 hA.le,
      (div_le_iff₀ hA).mpr (by rw [mul_comm];exact hmem.2)⟩
    obtain ⟨K,_,hk,hm⟩ := hu.2.1
    filter_upwards [hs (t/A) ht',hm (t/A) ht'] with x hx hy
    have hdif : entropy γ (F (U (t/A) x)) - entropy γ p =
        entropy γ (U (t/A) x) - entropy γ (unitMap a b z p) := by
      have h' := unit_entropy hiA hiB ((unit_physical ha hb γ z p).mpr hp) Z
      unfold Z at h'
      rw [unit_inverse ha hb] at h'
      unfold F Z
      rw [unit_entropy hiA hiB (hk hy)]
      linarith
    change |entropy γ (F (U (t/A) x)) - entropy γ p| ≤ _
    rw [hdif]
    exact hx.trans (by gcongr;exact le_max_left _ _)

end Glass
