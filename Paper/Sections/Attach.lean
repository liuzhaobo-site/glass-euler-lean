import Paper.Sections.Transport

open Set Real MeasureTheory Metric Filter
namespace Glass

theorem attach_contacts {γ : ℝ} {p : State} (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ L T H ρ δ : ℝ, 0 < L → 0 < T → 0 < H → 0 < ρ → ρ ≤ r → 0 ≤ δ →
    ∀ U V, Admissible γ L T U → Admissible γ L H V →
      Budget L T p ρ U → Budget L H p ρ V →
      EntropyBudget γ L T p δ U → EntropyBudget γ L H p δ V →
      ContactMatch γ L (U T) (V 0) → SliceEq L (V H) (const p) →
      ∃ s, T < s ∧ s ≤ T+C*H ∧ ∃ W, Admissible γ L s W ∧ Budget L s p (C*ρ) W ∧
        EntropyBudget γ L s p (3*δ) W ∧ SliceEq L (W 0) (U 0) ∧
        ∃ q, Physical γ q ∧ SliceEq L (W s) (const q) := by
  obtain ⟨r,hr,hk⟩ := nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show p ∈ {u | Physical γ u} from hp))
  obtain ⟨D,hd,hD⟩ := normalize_uniform hg (isCompact_closedBall p r) (fun _ h => hk h)
  let C := 1 + 2*D^2
  refine ⟨r,C,hr,by unfold C; positivity,?_⟩
  intro L T H ρ δ hL hT hH hρ hr' hδ U V hu hv bu bv su sv he hend
  have h₁ : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have h₂ : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr hH.le
  obtain ⟨u,v,hux,hvx,heu,hev,hm⟩ := align_contacts hg hL hρ
    ((closedBall_subset_closedBall hr').trans hk) (bu.2 T h₁) (bv.2 0 h₂) he (su T h₁) (sv 0 h₂)
  have h₃ := closedBall_subset_closedBall (x := p) hr' hux
  have h₄ := closedBall_subset_closedBall (x := p) hr' hvx
  have hpu : Physical γ u := hk h₃
  have hpv : Physical γ v := hk h₄
  obtain ⟨ht,_,hu'⟩ := hD u h₃
  obtain ⟨_,ht',hv'⟩ := hD v h₄
  have hm' : ‖p-v‖ ≤ ρ := by rw [norm_sub_rev,← dist_eq_norm]; exact mem_closedBall.mp hvx
  obtain ⟨bv',sv'⟩ := recenter_budget hρ bv sv hm' (by rw [abs_sub_comm];exact hev : |entropy γ p - entropy γ v| ≤ δ)
  obtain ⟨s,hs,hs',Z,hz,bz,sz,h0,q,hq,hend'⟩ := transport_contact hg hpv
    (div_pos (one_pos.trans hg) hpv.1) (inv_pos.mpr hpv.2)
    (div_pos (one_pos.trans hg) hpu.1) (inv_pos.mpr hpu.2)
    hd (add_pos hρ hρ) hH ht' ht (z := unitShift γ v) (w := unitShift γ u)
    (fun x y => (hv' x y).1) (fun x y => (hu' x y).2)
    ((normalized_eq hg hpv).trans (normalized_eq hg hpu).symm)
    hv bv' sv' (g := U T) hm hend hp
  have hnorm : ‖u-p‖ ≤ ρ := by rw [← dist_eq_norm];exact mem_closedBall.mp hux
  obtain ⟨bz',sz'⟩ := recenter_budget (by positivity) bz sz hnorm heu
  have hz' : Budget L s p (C*ρ) Z := by
    apply budget_mono bz'
    unfold C
    exact le_of_eq (by ring)
  have bu' : Budget L T p (C*ρ) U := budget_mono bu
    (le_mul_of_one_le_left hρ.le (by unfold C; nlinarith [sq_nonneg D]))
  obtain ⟨hw,bw⟩ := concatenate hg hT hs hu hz bu' hz' (he := h0.symm)
  refine ⟨T+s,by linarith,?_,_,hw,bw,?_,?_,q,hq,?_⟩
  · unfold C
    nlinarith [mul_nonneg (sq_nonneg D) hH.le]
  · intro t ht
    by_cases h : t ≤ T
    · rw [joinPath,ite_eq_left h]
      filter_upwards [su t ⟨ht.1,h⟩] with x hx
      linarith
    · rw [joinPath,ite_eq_right h]
      filter_upwards [sz' (t-T) ⟨by linarith,by linarith [ht.2]⟩] with x hx
      linarith
  · rw [joinPath,ite_eq_left hT.le]
    exact EventuallyEq.rfl
  · rw [joinPath,ite_eq_right (by linarith : ¬T+s ≤ T),add_sub_cancel_left]
    exact hend'

end Glass
