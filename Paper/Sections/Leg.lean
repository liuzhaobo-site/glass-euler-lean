import Paper.Sections.MapNear
import Paper.Sections.LegTrans
import Paper.Sections.UniformLip

open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace Glass

variable {γ L T ρ η : ℝ} {U : Path} {p : State}

theorem near_conserved (hg : 1 < γ) (hp : Physical γ p) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Profile, Near L (primitive γ p) ε f →
      Near L p δ (conserved γ ∘ f) ∧ SliceEq L (primitive γ ∘ conserved γ ∘ f) f := by
  let a := primitive γ p
  obtain ⟨C,hC⟩ := ((conserved_smooth γ).contDiffOn).exists_lipschitzOnWith
    (by decide) (convex_closedBall a 1) (isCompact_closedBall a 1)
  have ha : 0 < a 0 := hp.1
  let ε := min 1 (min (a 0/2) (δ/(C+1)))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,?_⟩
  intro f hf
  have hc : (C:ℝ)*ε ≤ δ := by
    have h : ε ≤ δ/(C+1) := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity : 0 < (C:ℝ)+1)).mp h]
  have hn := near_map he hf (hC.mono (closedBall_subset_closedBall
    (show ε ≤ 1 from min_le_left _ _)))
  rw [conserved_primitive hg hp] at hn
  refine ⟨⟨hn.1,hn.2.trans (ENNReal.ofReal_le_ofReal hc)⟩,?_⟩
  filter_upwards [near_ae he.le hf] with x hx
  apply primitive_conserved hg
  have hh : ‖f x - a‖ ≤ a 0/2 := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h := (PiLp.norm_apply_le (f x-a) 0).trans hh
  change ‖f x 0 - a 0‖ ≤ a 0 / 2 at h
  rw [Real.norm_eq_abs,abs_le] at h
  linarith [h.1]

theorem primitive_lip (hr : 0 < ρ) (hb : Budget L T p ρ U) (ht : TimeLip L T U)
    {C : ℝ≥0} (hc : LipschitzOnWith C (primitive γ) (closedBall p ρ)) :
    TimeLip L T (fun t => primitive γ ∘ U t) := by
  have hi (t : ℝ) (h : t ∈ Icc 0 T) := (near_map hr (hb.2 t h) hc).1
  obtain ⟨K,hK,hl⟩ := ht.2
  refine ⟨hi,C*K,by positivity,?_⟩
  intro s hs t ht'
  have hu := ((hb.2 t ht').1.sub (hb.2 s hs).1).norm
  simp only [Pi.sub_apply] at hu
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hl s hs t ht') C.coe_nonneg)
  unfold l1
  rw [← integral_const_mul]
  apply integral_mono_ae ((hi t ht').sub (hi s hs)).norm (hu.const_mul _)
  filter_upwards [near_ae hr.le (hb.2 t ht'),near_ae hr.le (hb.2 s hs)] with x hx hy
  have h := hc.dist_le_mul (x := U t x) (y := U s x)
    (by rwa [mem_closedBall,dist_eq_norm]) (by rwa [mem_closedBall,dist_eq_norm])
  rw [dist_eq_norm,dist_eq_norm] at h
  exact h

theorem leg_local (term : TerminationTarget) (reset : ConstantControl)
    {γ L η : ℝ} (hg : 1 < γ) (hL : 0 < L) (he : 0 < η)
    {K : Set State} (hK : IsCompact K) (hk : K ⊆ {u | Physical γ u}) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ K, ∀ q ∈ K, ‖q-p‖ < d → entropy γ p < entropy γ q →
      ∃ T, Leg γ L T η (primitive γ p) (primitive γ q) := by
  obtain ⟨c,r,C,A,hc,hr,hC,_,hfixed⟩ := fixed_of_termination term reset γ hg K hK hk
  obtain ⟨a,ha,ht⟩ := uniform_timeLip hg hK hk
  obtain ⟨b,hb,hp⟩ := primitive_uniform hg hK hk he
  let ρ := min r (min a b)
  have hρ : 0 < ρ := lt_min hr (lt_min ha hb)
  have hr' : ρ ≤ r := min_le_left _ _
  have hρa : ρ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hρb : ρ ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c*ρ,by positivity,?_⟩
  intro p h q h' hd hs
  let δ := min (c*ρ) ((entropy γ q - entropy γ p) / C)
  have hδ : 0 < δ := lt_min (by positivity) (div_pos (sub_pos.mpr hs) hC)
  obtain ⟨M,hM,hm⟩ := hp p h ρ hρ hρb
  obtain ⟨hT,hstep⟩ := hfixed p h L ρ δ hL hρ hr' hδ (min_le_left _ _) q (hk h') hd.le
    (by rw [mul_comm]; exact (le_div_iff₀ hC).mp (min_le_right _ _))
  obtain ⟨ε,hε,hf⟩ := near_conserved (L := L) hg (hk h) hδ
  refine ⟨_,hT,ε,hε,?_⟩
  intro f hn
  obtain ⟨h₁,h₂⟩ := hf f hn
  obtain ⟨_,_,U,hu,hbu,hi,hf'⟩ := hstep _ h₁
  have hU := ht p h L _ ρ hL hT hρ hρa U hu hbu
  obtain ⟨J,_,hj,hv⟩ := hu.2.1
  refine ⟨fun t => primitive γ ∘ U t,primitive_admissible hg hu,?_,
    primitive_lip hρ hbu hU hM,?_,?_,?_,?_⟩
  · intro t ht'
    filter_upwards [hv t ht'] with x hx
    exact hj hx
  · filter_upwards [hi,h₂] with x hx hy
    simp only [Function.comp_apply] at hy ⊢
    rw [hx]
    exact hy
  · filter_upwards [hf'] with x hx
    exact congrArg (primitive γ) hx
  · have heq (t : ℝ) (ht' : t ∈ Icc 0 (A * (L * (1 + (entropy γ q - entropy γ p) / ρ ^ 3)))) :
        SliceEq L (U t) (fun x => conserved γ (primitive γ (U t x))) := by
      filter_upwards [hv t ht'] with x hx
      exact (conserved_primitive hg (hj hx)).symm
    intro s hs'
    refine ⟨(hbu.1 s hs').1.congr (heq s hs'), (hbu.1 s hs').2.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact l1_of_eq (heq t ht') (heq s hs')
  · intro t ht'
    exact ((le_add_left le_rfl).trans (near_map hρ (hbu.2 t ht') hM).2).trans (ENNReal.ofReal_le_ofReal hm)

end Glass
