import GraphComplete12
import WholeLimit12

/-! Pass (4.5) to the completion in the initial-data metric.
The trace can be taken through any full sequence of actual histories
with a common transverse constant. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.Evolution12.Run.Graph
open New12 Cauchy12 MixedGrid12
variable {γ H X L κ T : ℝ} {K : Set (ℝ × ℝ × ℝ)} {Γ : ℝ → ℝ}
  {f g : Data} {u v : Profile}

theorem strip_dist (a : Fragment γ X H K 8 f) (b : Fragment γ X H K 8 g)
    (h : Later γ H K T) (i j : ℕ) (L : ℝ) :
    (∫ t in Ioo (0:ℝ) 8, l1 L (a.U i t) (b.U j t)) ≤
      8*(T*(dist (a.atTime 0 i) (b.atTime 0 j) + (a.δ i+a.B i) + (b.δ j+b.B j))) := by
  let R := T*(dist (a.atTime 0 i) (b.atTime 0 j) + (a.δ i+a.B i) + (b.δ j+b.B j))
  have hi : IntegrableOn (fun _ : ℝ => R) (Ioo 0 8) := integrableOn_const (by simp)
  have ht : (∫ _ in Ioo (0:ℝ) 8, R) = 8*R := by
    rw [setIntegral_const,Real.volume_real_Ioo_of_le (by norm_num),smul_eq_mul,sub_zero]
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun t => l1_nonneg _ _ _) hi ?_) ht.le
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
  have h₀ := Ioo_subset_Icc_self ht'
  have h₁ := a.int h₀ i
  have h₂ := b.int h₀ j
  have he := a.compare b h h₀ h₀ i j
  change dist (data γ (a.U i (a.u i+t))) (data γ (b.U j (b.u j+t))) ≤ R at he
  rw [data_dist h₁ h₂,show a.u i = 0 by linarith only [a.left i,a.right i],
      show b.u j = 0 by linarith only [b.left j,b.right j],zero_add] at he
  have hu := (a.actual i).integrable_shift t h₀
  have hv := (b.actual j).integrable_shift t h₀
  have hd : Integrable (fun x => ‖a.U i t x - b.U j t x‖) := by
    simpa only [Pi.sub_apply,sub_sub_sub_cancel_right] using (hu.sub hv).norm
  exact (setIntegral_le_integral hd (ae_of_all _ fun _ => norm_nonneg _)).trans he

theorem from_fragment (hg : 1 < γ) (hK : IsCompact K)
    (hk : 0 < κ) (hH : 0 ≤ H) (hm : Measurable Γ) (hi : ∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8)
    (h : Later γ H K T) (a : Fragment γ X H K 8 f)
    (ha : ∀ n, Tracked γ H K Γ κ (a.U n)) :
    ∃ u : Profile, Integrable u (dx L) ∧
      Tendsto (fun n => l1 L (graphTrace Γ (a.U n)) u) atTop (𝓝 0) := by
  apply trace_complete hg hK hk hH hm hi ha
  let A := fun n : ℕ × ℕ => ∫ t in Ioo (0:ℝ) 8, l1 L (a.U n.1 t) (a.U n.2 t)
  have pos (n) : 0 ≤ A n := integral_nonneg fun t => l1_nonneg L (a.U n.1 t) (a.U n.2 t)
  refine squeeze_zero pos (fun n : ℕ × ℕ => strip_dist a a h n.1 n.2 L) ?_
  have h₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have h₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have ht := (((((a.at_zero.comp h₁).dist (a.at_zero.comp h₂)).add
    (a.err.comp h₁)).add (a.err.comp h₂)).const_mul T).const_mul 8
  simpa only [Function.comp_def,dist_self,add_zero,mul_zero] using ht

def IsTrace (γ X H L κ : ℝ) (K : Set (ℝ × ℝ × ℝ)) (Γ : ℝ → ℝ) (f : Data) (u : Profile) : Prop :=
  Integrable u (dx L) ∧ ∃ a : Fragment γ X H K 8 f,
    (∀ n, Tracked γ H K Γ κ (a.U n)) ∧
    Tendsto (fun n => l1 L (graphTrace Γ (a.U n)) u) atTop (𝓝 0)

theorem trace_bound (hg : 1 < γ) (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {H X L κ T w : ℝ} {Γ : ℝ → ℝ} {f g : Data} {u v : Profile},
      0 < κ → 0 < w → w ≤ 4 → Measurable Γ → (∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8) →
      Later γ H K T → IsTrace γ X H L κ K Γ f u → IsTrace γ X H L κ K Γ g v →
      l1 L u v ≤ D*H*w/κ + w⁻¹*(8*(T*dist f g)) := by
  obtain ⟨D,hD,est⟩ := budget hg hK
  refine ⟨D,hD,?_⟩
  rintro H X L κ T w Γ f g u v hk hw hw' hm hi h ⟨hu,a,ha,ha'⟩ ⟨hv,b,hb,hb'⟩
  have h₁ := l1_tendsto (fun n => (ha n).integrable hm hi) (fun n => (hb n).integrable hm hi)
    hu hv ha' hb'
  have h₂ := (((((a.at_zero.dist b.at_zero).add a.err).add b.err).const_mul T).const_mul 8).const_mul w⁻¹
  simp only [add_zero] at h₂
  exact le_of_tendsto_of_tendsto' h₁ (h₂.const_add (D*H*w/κ)) fun n =>
    (est hk hw hw' hm hi (ha n) (hb n)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (strip_dist a b h n n L) (by positivity)))

theorem trace_continuous (hg : 1 < γ) (hK : IsCompact K)
    (hk : 0 < κ) (hH : 0 ≤ H) (hm : Measurable Γ) (hi : ∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8)
    (h : Later γ H K T) {α : Type*} {F : Filter α} {p : α → Data} {z : α → Profile}
    (hz : ∀ᶠ i in F, IsTrace γ X H L κ K Γ (p i) (z i))
    (hu : IsTrace γ X H L κ K Γ f u) (hp : Tendsto p F (𝓝 f)) :
    Tendsto (fun i => l1 L (z i) u) F (𝓝 0) := by
  obtain ⟨D,hD,est⟩ := trace_bound hg hK
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := D*H/κ
  have ha : 0 ≤ A := by unfold A; positivity
  let r := min 4 (ε/2/(A+1))
  have hr : 0 < r := by unfold r; positivity
  have hr' : D*H*r/κ ≤ ε/2 := by
    rw [show D*H*r/κ = A*r by unfold A; ring]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le).trans
      ((le_div_iff₀' (by positivity : 0 < A+1)).mp (min_le_right _ _))
  have hlim := (((hp.dist (tendsto_const_nhds (x := f))).const_mul T).const_mul 8).const_mul r⁻¹
  simp only [dist_self,mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε)),hz] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
  exact (est hk hr (min_le_left _ _) hm hi h hn' hu).trans_lt
    ((add_lt_add_of_le_of_lt hr' hn).trans_eq (add_halves ε))

theorem trace_unique (hg : 1 < γ) (hK : IsCompact K)
    (hk : 0 < κ) (hH : 0 ≤ H) (hm : Measurable Γ) (hi : ∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8)
    (h : Later γ H K T) (hu : IsTrace γ X H L κ K Γ f u) (hv : IsTrace γ X H L κ K Γ f v) :
    SliceEq L u v := by
  have hh := trace_continuous (F := (atTop : Filter ℕ)) (p := fun _ => f) (z := fun _ => u)
    hg hK hk hH hm hi h (Eventually.of_forall fun _ => hu) hv tendsto_const_nhds
  exact l1_zero_eq hu.1 hv.1 (tendsto_nhds_unique tendsto_const_nhds hh)

end Glass.Evolution12.Run.Graph
