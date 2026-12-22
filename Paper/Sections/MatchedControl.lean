import Paper.Sections.Matched

/-! §6. Reduction of the normalized termination estimate to a pair of
physical-time trajectories with matching contact profiles. -/
open Filter
namespace Glass

theorem unit_of_matched (hm : MatchedControl) : UnitTermination := by
  intro γ hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨r,D,hr,hD,attach⟩ := attach_contacts hg hp
  obtain ⟨c,C,b₀,hc,hC,hb₀,step⟩ := hm γ hg
  let K := max (C + D*C) (3*C)
  have htime : C + D*C ≤ K := le_max_left _ _
  have hsize : D*C ≤ K := (le_add_of_nonneg_left hC.le).trans htime
  have hent : 3*C ≤ K := le_max_right _ _
  refine ⟨c,K,min b₀ (r/C),hc,(mul_pos hD hC).trans_le hsize,
    lt_min hb₀ (div_pos hr hC),?_⟩
  intro b hb hsmall j hj hjb f hf
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hsmall
  have hρ : C*b ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hC).mp hb₂
  obtain ⟨T,H,hT,hH,ht,hh,U,V,hu,hv,bu,bv,su,sv,h0,he,hend⟩ :=
    step b hb hb₁ j hj hjb f hf
  obtain ⟨s,hs,hs',W,hw,bw,sw,hw₀,q,hq,hw₁⟩ :=
    attach 1 T H (C*b) (C*j*b^3) one_pos hT hH (mul_pos hC hb) hρ
      (by positivity) U V hu hv bu bv su sv he hend
  refine ⟨s,hT.trans hs,?_,q,hq,W,hw,budget_mono bw ?_,hw₀.trans h0,hw₁,?_⟩
  · have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    rw [mul_one]
    calc
      s ≤ T + D*H := hs'
      _ ≤ C*j + D*C := add_le_add ht (mul_le_mul_of_nonneg_left hh hD.le)
      _ ≤ (C + D*C)*j := by
        rw [add_mul]
        exact add_le_add le_rfl (le_mul_of_one_le_right (mul_pos hD hC).le hj')
      _ ≤ K*j := mul_le_mul_of_nonneg_right htime (Nat.cast_nonneg j)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsize hb.le
  · intro t ht'
    filter_upwards [sw t ht'] with x hx
    refine hx.trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hent (Nat.cast_nonneg j)) (by positivity)

theorem all_from_matched (hm : MatchedControl) :
    TerminationTarget ∧ LocalTarget ∧ GlobalTarget :=
  all_from_unit (unit_of_matched hm)

end Glass
