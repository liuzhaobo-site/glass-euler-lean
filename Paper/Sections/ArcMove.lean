import Paper.Sections.Geometry
import Paper.Sections.ArcSize

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ContDiff ENNReal
namespace Glass

variable {γ ε L m ρ : ℝ}

theorem arc_admissible (hg : 1 < γ) (he : ε^2 = 1) (q v S d : ℝ)
    {a : ℝ → ℝ} (ha : Continuous a) {T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (ho : ∀ t ∈ Icc 0 T, StrictAntiOn
      (fun y => a y + (arcSpeed γ ε q S d ∘ turn ε) y*t) (Icc 0 1)) :
    Admissible γ L T (fun t x => (arc γ ε q v S d ∘ turn ε)
      (layer a (arcSpeed γ ε q S d ∘ turn ε) t x)) := by
  have ht : Continuous (turn ε) := by unfold turn; fun_prop
  have hf := (arc_smooth γ ε q v S d).continuous.comp ht
  have hs := (arcSpeed_smooth γ ε q S d).continuous.comp ht
  refine ⟨(hf.measurable.comp (layer_measurable ha hs)).aestronglyMeasurable,
    ⟨_,(isCompact_Icc (a := (0:ℝ)) (b := 1)).image hf,?_,?_⟩,?_,?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact arc_physical hg _ _ _ _ _ _
  · intro t _
    exact Eventually.of_forall fun x => ⟨_,layer_mem ha hs t x,rfl⟩
  · intro i φ hφ
    obtain ⟨h₁,h₂,h₃⟩ := arc_conservation hg he q v S d i
    obtain ⟨h₁',h₂',h₃'⟩ := turn_pair ε h₁ h₂ h₃
    exact layer_weak hL hT ha hs ho h₁' h₂' h₃' hφ
  · intro E Q hq φ hφ _
    obtain ⟨h₁,h₂,h₃⟩ := arc_entropy_pair hg he q v S d hq
    obtain ⟨h₁',h₂',h₃'⟩ := turn_pair ε h₁ h₂ h₃
    exact (layer_weak hL hT ha hs ho h₁' h₂' h₃' hφ).ge

theorem arc_move (hg : 1 < γ) (M : ℝ) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ ε q v S d : ℝ,
    ε^2 = 1 → |q| ≤ M → |v| ≤ M → |S| ≤ M → |d| ≤ 1 → C*|d| ≤ m/4 →
    ∀ (L ρ : ℝ) (p : State), 0 < L → ‖gasState γ q v S - p‖ + 3*(C*|d|) ≤ ρ →
      let u := gasState γ q v S
      let w := gasState γ (simpleQ ε q d) (simpleV γ ε q v S d) S
      ‖w-u‖ ≤ C*|d| ∧ Reach γ L (period L m) p ρ (const u) w := by
  obtain ⟨m,C,hm,hC,h⟩ := arc_size hg M
  refine ⟨m,C,hm,hC,?_⟩
  intro ε q v S d he hq hv hS hd hsmall L ρ p hL hρ
  let F := arc γ ε q v S d
  let s := arcSpeed γ ε q S d ∘ turn ε
  let a := intercept ε L
  let W : Path := fun t x => (F ∘ turn ε) (layer a s t x)
  have ht : Continuous (turn ε) := by unfold turn; fun_prop
  have ha : Continuous a := by unfold a intercept; fun_prop
  have hs : Continuous s := (arcSpeed_smooth γ ε q S d).continuous.comp ht
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨hb,hl⟩ := h ε q v S d he hq hv hS hd
  have hm' (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : m ≤ ε*s y :=
    hb _ (turn_mem he hy)
  have ho := front_order (s := s) hL hm (fun y hy z hz => by
    have hi := (hl _ (turn_mem he hy) _ (turn_mem he hz)).2
    rw [turn_dist he] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right hsmall (abs_nonneg _))) ε
  have hc : 0 ≤ C*|d| := by positivity
  have hF : LipschitzOnWith ⟨C*|d|,hc⟩ (F ∘ turn ε) (Icc 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hi := (hl _ (turn_mem he hy) _ (turn_mem he hz)).1
    rw [turn_dist he] at hi
    rw [dist_eq_norm,Real.dist_eq]
    exact hi
  have hf₀ : F 0 = gasState γ q v S := arc_zero _ _ _ _ _ _
  have hf₁ : F 1 = gasState γ (simpleQ ε q d) (simpleV γ ε q v S d) S := by simp [F,arc]
  have hne (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : ‖F y - F 0‖ ≤ C*|d| := by
    have hi := (hl y hy 0 h0).1
    rw [sub_zero,abs_of_nonneg hy.1] at hi
    exact hi.trans (mul_le_of_le_one_right hc hy.2)
  dsimp only
  rw [← hf₀, ← hf₁]
  have hper : 0 < period L m := by unfold period; positivity
  refine ⟨hne 1 h1,hper,arc_physical hg _ _ _ _ _ _, W,
    arc_admissible hg he q v S d ha hL hper ho,
    layer_budget ha hs ho (layer_mem ha hs) hF ?_,?_,?_⟩
  · change ‖F (turn ε 0) - p‖ + 2 * (C*|d|) ≤ ρ
    have hh := dist_triangle (F (turn ε 0)) (F 0) p
    simp only [dist_eq_norm] at hh
    rw [← hf₀] at hρ
    linarith [hne _ (turn_mem he h0)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change F (turn ε (layer (intercept ε L) s 0 x)) = F 0
    rw [(layer_ends he hL hm hm' x hx).1, show turn ε ((1-ε)/2) = 0 by
      unfold turn; linear_combination -he/2]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change F (turn ε (layer (intercept ε L) s (period L m) x)) = F 1
    rw [(layer_ends he hL hm hm' x hx).2, show turn ε ((1+ε)/2) = 1 by
      unfold turn; linear_combination he/2]

end Glass
