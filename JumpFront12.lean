import JumpZoom12
import Liu12
import Paper.Sections.FrontIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! At each nonhorizontal approximate jump, a centred tangent gives
the Rankine–Hugoniot equality, all entropy defects, and the Liu test
on the nonstationary branches. No rectifiability or chain-rule
assumption enters this direction. -/
noncomputable section
open Set MeasureTheory Filter Function
open scoped Topology
namespace Glass.JumpSign12
open New12
variable {γ L T ρ s : ℝ} {p u v : State} {U : Path} {z : ℝ × ℝ} {φ : Test}

theorem centre_test : ∃ φ : Test, IsTest 2 2 φ ∧ (∀ y, 0 ≤ φ y) ∧ φ (1,1) = 1 := by
  have h : (1,1) ∈ strip 2 2 := by norm_num [strip]
  have ho : IsOpen (strip 2 2) := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨ψ,hs,hc,hd,hr,he⟩ := exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds h)
  exact ⟨ψ,⟨hd,hc,hs⟩,fun x => (hr (mem_range_self x)).1,he⟩

theorem line_pos (hφ : IsTest 2 2 φ) (hn : ∀ y, 0 ≤ φ y) (he : φ (1,1) = 1)
    (Y : ℝ → ℝ × ℝ) (hc : Continuous Y) (ho : Y 1 = (1,1))
    (ht : ∀ t, Y t ∈ strip 2 2 → t ∈ Ioo (0:ℝ) 2) :
    0 < ∫ t in Ioo (0:ℝ) 2, φ (Y t) := by
  have hi : tsupport (φ ∘ Y) ⊆ Ioo (0:ℝ) 2 := fun x hx =>
    ht x (hφ.2.2 (tsupport_comp_subset_preimage φ hc hx))
  have hk : HasCompactSupport (φ ∘ Y) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hi.trans Ioo_subset_Icc_self)
  change 0 < ∫ t in Ioo (0:ℝ) 2, (φ ∘ Y) t
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    image_eq_zero_of_notMem_tsupport (mt (@hi x) hx))]
  have h1 : (φ ∘ Y) 1 ≠ 0 := by rw [comp_apply,ho,he]; norm_num
  exact (hφ.1.continuous.comp hc).integral_pos_of_hasCompactSupport_nonneg_nonzero hk
    (fun _ => hn _) h1

theorem const_zero (hp : IsTest 2 2 φ) (u : State) (E Q : State → ℝ) :
    weak 2 2 (fun _ => const u) E Q φ = 0 := by
  have hw := (constant_tail (T := 0) (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ) ≤ 2) hp (E u) (Q u)).2
  have hz (x : ℝ) : φ (0,x) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl (0:ℝ)) (hp.2.2 h).1.1)
  have hm : volume.restrict (strip 2 2) = volume.restrict (Ico 0 2 ×ˢ Ioo 0 2) := by
    simp only [strip,Measure.volume_eq_prod,← Measure.prod_restrict,restrict_Ioo_eq_restrict_Ico]
  unfold weak
  rw [hm]
  simpa only [const,hz,mul_zero,integral_zero,neg_zero] using hw

theorem front_laws (h : WeakLaws γ (frontPath s (1-s) u v)) :
    s • (v-u) = flux γ v - flux γ u ∧
      ∀ E Q, EntropyPair γ E Q → Q v-Q u ≤ s*(E v-E u) := by
  obtain ⟨φ,hφ,hn,he⟩ := centre_test
  have hpos := line_pos hφ hn he (fun t => (t,1-s+s*t)) (by fun_prop)
    (by simp) (fun _ hy => hy.1)
  have h₂ : (0:ℝ) < 2 := by norm_num
  constructor
  · ext i
    have hi := h.1 i φ hφ
    rw [front_weak h₂ h₂ hφ,const_zero hφ,zero_add,mul_eq_zero] at hi
    change s * (v i-u i) = flux γ v i - flux γ u i
    linarith only [hi.resolve_right hpos.ne']
  intro E Q hp
  have hj := h.2 E Q hp φ hφ hn
  rw [front_weak h₂ h₂ hφ,const_zero hφ,zero_add] at hj
  linarith only [nonneg_of_mul_nonneg_left hj hpos]

theorem tangent_liu (hg : 1 < γ) (ha : Admissible γ L T U) (hb : Budget L T p ρ U)
    (hz : z ∈ strip L T) (hu : Physical γ u) (hv : Physical γ v) (hne : u ≠ v)
    (hj : Tangent U z (frontPath s (1-s) u v)) :
    s • (v-u) = flux γ v - flux γ u ∧
    (s = 0 ∨ Liu γ u s (Real.log (pressure γ v) - Real.log (pressure γ u))) := by
  obtain ⟨hr,he⟩ := front_laws (tangent_laws hg ha hb hz hj)
  refine ⟨hr,or_iff_not_imp_left.mpr fun hs => ?_⟩
  exact (liu_entropy hg hu hv hne hs hr).1.mpr he

end Glass.JumpSign12
