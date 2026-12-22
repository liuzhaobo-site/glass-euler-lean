import Next.TrainNear
import Next.WindowNorm

open Set Metric
namespace Glass

theorem train_scales {γ : ℝ} (hg : 1 < γ) {ε : ℝ} (he : 0 < ε) :
    ∃ η R : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < R ∧
      ∀ {n : ℕ} {c b : ℝ} {f : Profile} (h : TrainData n c b),
      0 < b → b ≤ η → c ≤ 1 → Near 1 (reference γ) b f →
      let p := reference γ
      let g := fun x => train γ b h.w h.z f (x-1)
      Near 2 p ε g ∧ initialSize p (fun y => g (2*y)) ∈ Icc 0 (R*b) ∧
      initialSize (soundPair γ p) (fun y => soundPair γ (g (2*y))) ∈ Icc 0 (R*b) := by
  obtain ⟨C,hC,H⟩ := train_near hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨r,hr,hD⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  obtain ⟨D,hD'⟩ := ((soundPair_smooth γ).mono hD).exists_lipschitzOnWith
    (by decide) (convex_closedBall (reference γ) r) (isCompact_closedBall _ _)
  let η := min 1 (min (ε/C) (r/C))
  refine ⟨η,((D:ℝ)+1)*C,by unfold η; positivity,min_le_left _ _,by positivity,?_⟩
  intro n c b f h hb hb' hc hf p g
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb'
  have hε := (le_div_iff₀' hC).mp (le_min_iff.mp hb₂).1
  have hr' := (le_div_iff₀' hC).mp (le_min_iff.mp hb₂).2
  have hw := H h hb.le hb₁ hc hf
  have hu := window_near (U := fun _ => g) (by norm_num : (0:ℝ) < 2) hw
  have hx := near_map (mul_pos hC hb) hu (hD'.mono (closedBall_subset_closedBall hr'))
  obtain ⟨hv,hv',_⟩ := exact_initial_size (mul_pos hC hb).le hu
  obtain ⟨ha,ha',_⟩ := exact_initial_size (mul_nonneg D.coe_nonneg (mul_pos hC hb).le) hx
  refine ⟨⟨hw.1,hw.2.trans (ENNReal.ofReal_le_ofReal hε)⟩,⟨hv,hv'.trans ?_⟩,ha,ha'.trans ?_⟩
  · nlinarith only [mul_nonneg D.coe_nonneg (mul_pos hC hb).le]
  · nlinarith only [mul_pos hC hb]

end Glass
