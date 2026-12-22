import Train12
import Next.RecordedCompact
open Set MeasureTheory Real Metric
open scoped ContDiff ENNReal
namespace Glass.New12

theorem spine {ρ b : ℝ} {f : Profile} {p : State} (hr : 0 ≤ ρ)
    (h : Near 1 p ρ f) (hb : ∀ x ∈ Ioo (0:ℝ) (1/2), b ≤ f x 1 - p 1) :
    b ≤ initialSize p f := by
  obtain ⟨hn,_,_,hz⟩ := exact_initial_size hr h
  have hm : dx (1/2) ≤ dx 1 :=
    Measure.restrict_mono_set _ (Ioo_subset_Ioo_right (by norm_num : (1:ℝ)/2 ≤ 1))
  have hi : ∀ᵐ x ∂dx (1/2), ‖f x-p‖ ≤ initialSize p f := ae_mono hm (near_ae hn hz)
  have : NeZero (dx (1/2)) := ⟨by
    intro he
    have h₀ : dx (1/2) univ = 0 := by rw [he]; simp
    norm_num [dx,Real.volume_Ioo] at h₀⟩
  obtain ⟨y,hy,hq⟩ := (hi.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact (hb y hq).trans ((le_abs_self _).trans ((PiLp.norm_apply_le (f y-p) 1).trans hy))

theorem train_floor {γ : ℝ} (hg : 1 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {n : ℕ} {c b : ℝ} {f : Profile} (h : TrainData n c b),
      0 < b → b ≤ η → c ≤ 1 → Near 1 (reference γ) b f →
      let p := reference γ
      let g := fun x => train γ b h.w h.z f (x-3)
      b ≤ initialSize p (fun y => g (4*y)) ∧
      b ≤ initialSize (soundPair γ p) (fun y => soundPair γ (g (4*y))) := by
  obtain ⟨C,hC,H⟩ := train_near hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨r,hr,hD⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  obtain ⟨D,hD'⟩ := ((soundPair_smooth γ).mono hD).exists_lipschitzOnWith
    (by decide) (convex_closedBall (reference γ) r) (isCompact_closedBall _ _)
  refine ⟨min 1 (r/C),by positivity,?_⟩
  intro n c b f h hb hb' hc hf p g
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb'
  have hr' := (le_div_iff₀' hC).mp hb₂
  have hw := H h hb.le hb₁ hc hf
  have hu := window_near (U := fun _ => g) (by norm_num : (0:ℝ) < 4) hw
  have hx := near_map (mul_pos hC hb) hu (hD'.mono (closedBall_subset_closedBall hr'))
  have he (x : ℝ) (ha : x ∈ Ioo (0:ℝ) (1/2)) : b ≤ g (4*x) 1 - p 1 := by
    have ht := (train_spec (b := b) hg h.w h.z f).2.2 (4*x-3)
      ⟨by linarith [ha.1],by linarith [ha.2]⟩
    change b ≤ train γ b h.w h.z f (4*x-3) 1 - 0
    rw [ht.2.2.2,sub_zero,trainQ]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by split; exact h.nonneg i; exact le_rfl)
  exact ⟨spine (mul_pos hC hb).le hu he,
    spine (mul_nonneg D.coe_nonneg (mul_pos hC hb).le) hx he⟩
end Glass.New12

