import Paper.Sections.CoordSize
import Paper.Sections.GapUniform
import Paper.Sections.Reset
import Paper.Sections.Characteristics

/-! Two fixed-entropy arcs with uniform coordinate and strength bounds. -/
open Set Real
namespace Glass

theorem reset_size {γ : ℝ} (hg : 1 < γ)
    {K : Set State} (hK : IsCompact K) (hk : K ⊆ {u | Physical γ u}) :
    ∃ r M : ℝ, 0 < r ∧ 1 ≤ M ∧ ∀ p ∈ K, ∀ u v : State, ∀ δ : ℝ, 0 < δ → δ ≤ r →
      ‖u-p‖ ≤ δ → ‖v-p‖ ≤ δ → entropy γ v = entropy γ u →
      ∃ ε q w S d q' w' d' : ℝ, ε^2 = 1 ∧ |q| ≤ M ∧ |w| ≤ M ∧ |S| ≤ M ∧
      |q'| ≤ M ∧ |w'| ≤ M ∧ |d| ≤ M*δ ∧ |d'| ≤ M*δ ∧ gasState γ q w S = u ∧
      simpleQ ε q d = q' ∧ simpleV γ ε q w S d = w' ∧
      gasState γ (simpleQ (-ε) q' d') (simpleV γ (-ε) q' w' S d') S = v := by
  obtain ⟨r,M,hr,hm,hcoord⟩ := coord_size hg hK hk
  obtain ⟨r',C,hr',hc,hgap⟩ := gap_uniform hg hm
  have hm' := zero_le_one.trans hm
  have hc' := zero_le_one.trans hc
  have hM : M ≤ M + C := le_add_of_nonneg_right hc'
  refine ⟨min r (min r' 1),M+C,lt_min hr (lt_min hr' one_pos),hm.trans hM,?_⟩
  intro p hp u v δ hd hδ hu hv hs
  obtain ⟨hδr,hδ'⟩ := le_min_iff.mp hδ
  obtain ⟨hδr',hδ1⟩ := le_min_iff.mp hδ'
  obtain ⟨hu',hq₀,hw₀,hS,h₀⟩ := hcoord p hp u (hu.trans hδr)
  obtain ⟨hv',hq₁,_,_,h₁⟩ := hcoord p hp v (hv.trans hδr)
  let q₀ := log (pressure γ u)
  let q₁ := log (pressure γ v)
  let S := entropy γ u
  have hq : |q₁-q₀| ≤ 2*M*δ := by
    apply (abs_sub_le q₁ (log (pressure γ p)) q₀).trans
    rw [abs_sub_comm _ q₀]
    exact (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hv hm'))
      (h₀.trans (mul_le_mul_of_nonneg_left hu hm'))).trans_eq (by ring)
  have hw : |v 1 - u 1| ≤ 2*δ := by
    have h : |v 1 - u 1| ≤ ‖v-u‖ := PiLp.norm_apply_le (v-u) 1
    rw [two_mul]
    exact h.trans ((norm_sub_le_norm_sub_add_norm_sub v p u).trans
      (add_le_add hv ((norm_sub_rev p u).le.trans hu)))
  obtain ⟨ε,q,w,d,d',hε,heq,hew,heq',hew',_,_,hz⟩ :=
    equal_entropy_reset hg q₀ (u 1) q₁ (v 1) S
  obtain ⟨hb,hb',hG⟩ := hgap q₀ q₁ q S δ hq₀ hq₁ hS hd hδr' hq
    (hz.trans (add_le_add le_rfl hw))
  have hε' : |ε| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [sq_abs, hε, one_pow])
  have hCδ : C*δ ≤ C := mul_le_of_le_one_right hc' hδ1
  have hC : C*δ ≤ (M+C)*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hm') hd.le
  refine ⟨ε,q₀,u 1,S,d,q,w,d',hε,hq₀.trans hM,hw₀.trans hM,hS.trans hM,
    ?_,?_,?_,?_,gasState_surj hg hu',heq,hew,?_⟩
  · calc
      |q| = |q₀ + (q-q₀)| := by rw [add_sub_cancel]
      _ ≤ M+C := (abs_add_le _ _).trans (add_le_add hq₀ (hb.trans hCδ))
  · rw [← hew, simpleV_eq_gap, heq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,hε',one_mul]
    exact add_le_add hw₀ (hG.trans hCδ)
  · rw [← heq,simpleQ,add_sub_cancel_left,abs_mul,hε',one_mul] at hb
    exact hb.trans hC
  · rw [← heq',simpleQ,add_sub_cancel_left,abs_mul,abs_neg,hε',one_mul] at hb'
    exact hb'.trans hC
  · rw [heq',hew']
    unfold S
    rw [← hs]
    exact gasState_surj hg hv'

end Glass
