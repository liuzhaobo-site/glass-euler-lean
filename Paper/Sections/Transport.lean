import Paper.Sections.Align
import Paper.Sections.Join

noncomputable section
open Set Real MeasureTheory Metric Filter
namespace Glass
variable {γ L T S ρ δ D : ℝ} {U V : Path} {p u v : State}

def EntropyBudget (γ L T : ℝ) (p : State) (δ : ℝ) (U : Path) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, |entropy γ (U t x) - entropy γ p| ≤ δ

theorem recenter_budget (hr : 0 < ρ) (hb : Budget L T p ρ U)
    (hs : EntropyBudget γ L T p δ U) (h : ‖p-u‖ ≤ D)
    (he : |entropy γ p - entropy γ u| ≤ S) :
    Budget L T u (ρ+D) U ∧ EntropyBudget γ L T u (δ+S) U := by
  refine ⟨budget_mono (r := ρ+‖p-u‖) ⟨hb.1, fun t ht =>
    near_recenter hr.le (hb.2 t ht) u⟩ (by gcongr),?_⟩
  intro t ht
  filter_upwards [hs t ht] with x hx
  exact (abs_sub_le (entropy γ (U t x)) (entropy γ p) (entropy γ u)).trans (add_le_add hx he)

theorem scale_path {a b z : ℝ} (hg : 1 < γ) (hp : Physical γ p) (ha : 0 < a) (hb : 0 < b)
    (hD : 0 < D) (hr : 0 < ρ)
    (hl : ∀ x y, dist (unitMap a b z x) (unitMap a b z y) ≤ D * dist x y)
    (hu : Admissible γ L T U) (hB : Budget L T p ρ U) (hs : EntropyBudget γ L T p δ U) :
    Admissible γ L (unitTime a b*T) (unitPath a b z U) ∧
    Budget L (unitTime a b*T) (unitMap a b z p) (D*ρ) (unitPath a b z U) ∧
    EntropyBudget γ L (unitTime a b*T) (unitMap a b z p) δ (unitPath a b z U) := by
  refine ⟨unit_admissible hg ha hb z hu,unit_budget ha hb hD hl hr hB,?_⟩
  intro t ht
  have h : 0 < unitTime a b := sqrt_pos.mpr (div_pos ha hb)
  have h' : t / unitTime a b ∈ Icc 0 T :=
    ⟨div_nonneg ht.1 h.le,(div_le_iff₀ h).mpr (by rw [mul_comm]; exact ht.2)⟩
  obtain ⟨K,_,hk,hm⟩ := hu.2.1
  filter_upwards [hs _ h',hm _ h'] with x hx hy
  unfold unitPath
  rw [unit_entropy ha hb (hk hy),unit_entropy ha hb hp,add_sub_add_right_eq_sub]
  exact hx

theorem transport_contact {a b z e f w : ℝ} (hg : 1 < γ) (hv : Physical γ v)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hf : 0 < f)
    (hD : 0 < D) (hr : 0 < ρ) (hT : 0 < T)
    (ht : unitTime a b ≤ D) (ht' : 1/D ≤ unitTime e f)
    (hl : ∀ x y, dist (unitMap a b z x) (unitMap a b z y) ≤ D * dist x y)
    (hl' : ∀ x y, dist x y ≤ D * dist (unitMap e f w x) (unitMap e f w y))
    (hc : unitMap a b z v = unitMap e f w u)
    (hu : Admissible γ L T U) (hB : Budget L T v ρ U) (hs : EntropyBudget γ L T v δ U)
    {g : Profile} (hm : SliceEq L (unitMap e f w ∘ g) (unitMap a b z ∘ U 0))
    (hend : SliceEq L (U T) (const p)) (hp : Physical γ p) :
    ∃ s, 0 < s ∧ s ≤ D*(D*T) ∧ ∃ V, Admissible γ L s V ∧ Budget L s u (D*(D*ρ)) V ∧
      EntropyBudget γ L s u δ V ∧ SliceEq L (V 0) g ∧
      ∃ q, Physical γ q ∧ SliceEq L (V s) (const q) := by
  let Z := -w/√(e*f)
  let F := unitMap e⁻¹ f⁻¹ Z
  let A := unitTime e⁻¹ f⁻¹
  let B := unitTime a b
  have hi := inv_pos.mpr he
  have hj := inv_pos.mpr hf
  have hA : 0 < A := sqrt_pos.mpr (div_pos hi hj)
  have hB' : 0 < B := sqrt_pos.mpr (div_pos ha hb)
  have hA' : A ≤ D := by
    have ht0 : 0 < unitTime e f := sqrt_pos.mpr (div_pos he hf)
    rw [one_div,inv_le_comm₀ hD ht0] at ht'
    rwa [show A = (unitTime e f)⁻¹ by
      unfold A unitTime
      rw [← Real.sqrt_inv]
      congr 1
      field_simp]
  have hF (x y : State) : dist (F x) (F y) ≤ D * dist x y := by
    have h' := hl' (F x) (F y)
    unfold F Z at h' ⊢
    rwa [unit_right_inverse he hf,unit_right_inverse he hf] at h'
  obtain ⟨ha₁,ha₂,ha₃⟩ := scale_path hg hv ha hb hD hr hl hu hB hs
  obtain ⟨hb₁,hb₂,hb₃⟩ := scale_path hg ((unit_physical ha hb γ z v).mpr hv)
    hi hj hD (mul_pos hD hr) hF ha₁ ha₂ ha₃
  unfold Z at hb₂ hb₃
  rw [hc,unit_inverse he hf] at hb₂ hb₃
  refine ⟨A*(B*T),mul_pos hA (mul_pos hB' hT),?_,_,hb₁,hb₂,hb₃,?_,
    F (unitMap a b z p),(unit_physical hi hj γ Z _).mpr ((unit_physical ha hb γ z p).mpr hp),?_⟩
  · exact mul_le_mul hA' (mul_le_mul_of_nonneg_right ht hT.le)
      (mul_pos hB' hT).le hD.le
  · filter_upwards [hm] with x hx
    change unitMap e f w (g x) = unitMap a b z (U 0 x) at hx
    simp only [unitPath,zero_div,← hx,Z,unit_inverse he hf]
  · filter_upwards [hend] with x hx
    change F (unitMap a b z (U (A*(B*T)/A/B) x)) = F (unitMap a b z p)
    rw [mul_div_cancel_left₀ _ hA.ne',mul_div_cancel_left₀ _ hB'.ne',hx]
    rfl

end Glass
