import Controlled12

/-! Uniform horizontal L¹ stability implies stability of the terminal
graph. A thin layer is first fixed independently of the parameter. -/
noncomputable section
open Set MeasureTheory Filter Metric Real
open scoped Topology ENNReal
namespace Glass.Green12.Controlled
open New12 New12.Trains Relay12 FinishStrip12
variable {γ b D δ L : ℝ} {f g : Profile} {U V : Path} {n : ℕ}
    {A : Type*} [TopologicalSpace A]
local notation "I" => Ioo (0:ℝ) 1

theorem graph_cost (hg : 1 < γ) (hb : 0 < b) (hn : 2*width n < 1)
    (hL : 0 ≤ L) (hw : ∀ z ∈ strip 1 8, weight 6 (d γ b) n z ≤ L)
    (hU : TimeLip 1 8 U) (hV : TimeLip 1 8 V)
    (hi : Integrable f (dx 1)) (hj : Integrable g (dx 1))
    (hf : RetainedWith γ b D U f) (hk : RetainedWith γ b D V g)
    (hδ : 0 < δ) (hc : ∀ t ∈ Ioo (0:ℝ) 8, l1 1 (U t) (V t) ≤ δ) :
    l1 1 f g ≤ D*(2*width n)+δ+(D*(2*width n)+δ)+8*((δ+δ+δ)*L) := by
  have hs (x : ℝ) (h : x ∈ I) :
      0 ≤ line 6 (d γ b) x ∧ line 6 (d γ b) x + 2*width n ≤ 8 := by
    have h' := bounds hg hb 0 le_rfl x (Ioo_subset_Icc_self h)
    rw [zero_add,zero_add] at h'
    exact ⟨h'.1,(add_le_add_right hn.le _).trans h'.2⟩
  have ht {X : Path} {p : Profile} (hr : RetainedWith γ b D X p) (ht : TimeLip 1 8 X) :=
    hr (a := 0) (W := X) (fun t _ => by rw [zero_add]) (by simpa only [zero_add] using ht)
      _ (mul_pos zero_lt_two (width_pos n)) δ hδ
  obtain ⟨A₁,h₁,ha,hu⟩ := ht hf hU
  obtain ⟨A₂,h₂,hb',hv⟩ := ht hk hV
  simp only [zero_add] at hu hv
  have H := section_bound (J := δ+δ+δ) (F := fun _ => 0) (g := fun x => ‖f x-g x‖) hs
    (integrable_zero _ _ _) (hi.sub hj).norm (h₁.add h₂) hw
  have hE (t : ℝ) (htt : t ∈ Ioo (0:ℝ) 8) :
      ∃ e : ℝ → ℝ, Integrable e (dx 1) ∧ (∀ x, 0 ≤ e x) ∧
      (∫ x, e x ∂dx 1) ≤ δ+δ+δ ∧ ∀ᵐ x ∂dx 1, weight 6 (d γ b) n (t,x) ≠ 0 →
        |0 - ‖f x-g x‖| ≤ (A₁ x+A₂ x) + e x := by
    obtain ⟨e,he,he₀,he₁,he₂⟩ := hu t htt
    obtain ⟨p,hp,hp₀,hp₁,hp₂⟩ := hv t htt
    have hi' : Integrable (fun x => ‖U t x-V t x‖) (dx 1) :=
      ((hU.1 t (Ioo_subset_Icc_self htt)).sub (hV.1 t (Ioo_subset_Icc_self htt))).norm
    refine ⟨fun x => e x+p x+‖U t x-V t x‖,(he.add hp).add hi',
      fun x => add_nonneg (add_nonneg (he₀ x) (hp₀ x)) (norm_nonneg _),?_,?_⟩
    · have hep : Integrable (fun x => e x+p x) (dx 1) := he.add hp
      rw [integral_add hep hi',integral_add he hp]
      exact add_le_add (add_le_add he₁ hp₁) (hc t htt)
    filter_upwards [show ∀ᵐ x ∂dx 1, x ∈ I from ae_restrict_mem measurableSet_Ioo] with x hx
    intro h
    have hs' := weight_support h
    have hs'' : gap 6 (d γ b) (t,x) ∈ Icc 0 (2*width n) :=
      ⟨(width_pos n).le.trans hs'.1,hs'.2⟩
    rw [zero_sub,abs_neg,abs_of_nonneg (norm_nonneg _)]
    have ha' := norm_sub_le_norm_sub_add_norm_sub (f x) (U t x) (g x)
    rw [norm_sub_rev (f x) (U t x)] at ha'
    linarith only [ha',norm_sub_le_norm_sub_add_norm_sub (U t x) (V t x) (g x),
      he₂ x hx hs'',hp₂ x hx hs'']
  have h := H hE hL
  simp only [zero_mul,integral_zero,zero_sub,abs_neg,Pi.add_apply] at h
  have hvol : (∫ _ : ℝ, (δ+δ+δ)*L ∂dx 8) = 8*((δ+δ+δ)*L) := by
    rw [dx,setIntegral_const,Real.volume_real_Ioo_of_le (by norm_num),sub_zero,smul_eq_mul]
  rw [hvol,integral_add h₁ h₂] at h
  exact ((le_abs_self _).trans h).trans (add_le_add_left (add_le_add ha hb') _)


def Horizontal (Y : A → Path) : Prop :=
  ∀ a (δ : ℝ), 0 < δ → ∀ᶠ z in 𝓝 a, ∀ t ∈ Ioo (0:ℝ) 8, l1 1 (Y a t) (Y z t) ≤ δ

theorem graph_continuous {Y : A → Path} {p : A → Profile}
    (hg : 1 < γ) (hb : 0 < b) (hy : ∀ a, TimeLip 1 8 (Y a))
    (hi : ∀ a, Integrable (p a) (dx 1)) (hr : ∀ a, RetainedWith γ b D (Y a) (p a))
    (hc : Horizontal Y) : ContinuousL1 p := by
  intro a ε hε
  have hl := (narrow.const_mul D).add (narrow.const_mul D)
  simp only [mul_zero,add_zero] at hl
  obtain ⟨n,hn,h₁⟩ := ((hl.eventually (gt_mem_nhds hε)).and
    (narrow.eventually (gt_mem_nhds zero_lt_one))).exists
  obtain ⟨L,hw⟩ := (show IsCompact (Rect 8) from isCompact_Icc.prod isCompact_Icc)
    |>.exists_bound_of_continuousOn (weight_cont 6 (d γ b) n).continuousOn
  have hw' (z : ℝ × ℝ) (h : z ∈ strip 1 8) : weight 6 (d γ b) n z ≤ max 0 L :=
    ((le_abs_self _).trans (hw _ ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩)).trans
      (le_max_right _ _)
  let F (δ : ℝ) := D*(2*width n)+δ+(D*(2*width n)+δ)+8*((δ+δ+δ)*max 0 L)
  have ht : Continuous F := by unfold F; fun_prop
  have hh : F 0 < ε := by simpa [F] using hn
  obtain ⟨δ,hδ,hδ'⟩ := ((ht.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.eventually
    (gt_mem_nhds hh) |>.and self_mem_nhdsWithin).exists
  filter_upwards [hc a δ hδ'] with z hz
  exact (graph_cost hg hb h₁ (le_max_left _ _) hw' (hy a) (hy z) (hi a) (hi z)
    (hr a) (hr z) hδ' hz).trans hδ.le

end Glass.Green12.Controlled
