import ScaleExist12
import SignedSharpCross12
import SignedSharpTargetCross12
import ContactCross12

/-! Sharp changes of the connecting vector. In the contact case the
strictly transverse estimate replaces the general cubic estimate. -/
noncomputable section
open Set Real Filter
namespace Glass.MixedGrid12
open Interaction12

variable {γ δ r B s α : ℝ} {K L : Set Triple} {d : Bool} {p q p' q' : Triple} {i : Fin 3}

def SharpFor (γ : ℝ) (K : Set Triple) (i : Fin 3) (r B : ℝ) : Prop :=
  ∀ d p q p' q' α s δ, p ∈ K → 0 ≤ δ → |α| ≤ r → ‖q‖ ≤ r → ‖q'‖ ≤ r →
    PairFront γ δ K d p q p' q' i α s →
    ‖q'-(q-waveSlot i (orient d*α))‖ ≤ B* |α| *(link γ p q).demand (link γ p' q') i δ

theorem sharp_one {γ : ℝ} (hg : 1 < γ) {K : Set Triple} (hK : IsCompact K) (i : Fin 3) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ B : ℝ in atTop, SharpFor γ K i r B := by
  let U := Icc (-1:ℝ) 1 ×ˢ K
  let L := K ∪ (fun z : ℝ × Triple => signedWave γ i z.1 z.2) '' U
  have hL : IsCompact L := hK.union ((isCompact_Icc.prod hK).image (signedWave_reg hg i).continuous)
  have sub : K ⊆ L := subset_union_left
  obtain ⟨r₀,B₀,hr₀,hB₀,h₀⟩ := signed_front_cross_sharp hg hL i
  obtain ⟨r₁,B₁,hr₁,hB₁,h₁⟩ := signed_target_cross_sharp hg hK i
  obtain ⟨r₂,B₂,hr₂,hB₂,h₂⟩ := contact_cross_base hg hK
  obtain ⟨r₃,B₃,hr₃,hB₃,h₃⟩ := contact_cross_target hg hK
  refine ⟨min (min r₀ r₁) (min r₂ r₃),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop B₀,eventually_ge_atTop B₁,
    eventually_ge_atTop B₂,eventually_ge_atTop B₃] with B hB₀' hB₁' hB₂' hB₃'
  intro d p q p' q' α s δ hp hd hα hq hq' ha
  simp only [le_min_iff] at hα hq hq'
  have hB := hB₀.trans_le hB₀'
  let D := (link γ p q).demand (link γ p' q') i δ
  have ht : ‖q-waveSlot i (waveComponent i q)‖ ≤ D :=
    (link_transverse γ p q i).trans ((le_add_of_nonneg_left hd).trans (Link.demand_lower _ _ _ _))
  have hw (hi : i ≠ 1) :
      ‖q-waveSlot i (waveComponent i q)‖+ |waveComponent i q| * |waveComponent i q'| +δ ≤ D := by
    unfold D Link.demand
    rw [ite_eq_right hi]
    change ‖transversePart q i‖+ |entry q i| * |entry q' i| +δ ≤
      δ+(link γ p q).rest i+ |entry q i| * |entry q' i|
    linarith only [link_transverse γ p q i]
  have lift (B' E : ℝ) (h₄ : B' ≤ B) (h₅ : 0 ≤ E) (h₆ : E ≤ D) :
      B'* |α| *E ≤ B* |α| *D := mul_le_mul
        (mul_le_mul_of_nonneg_right h₄ (abs_nonneg _)) h₆ h₅ (by positivity)
  cases d
  · obtain ⟨hs,he,hq''⟩ := (show FrontAccuracy γ δ K (signedFan γ p q) i α s ∧
        p' = p ∧ signedFan γ p' q' = spaceWave γ i α (signedFan γ p q) from ha)
    rw [he] at hq''
    have hneg : waveSlot i (orient false*α) = -(waveSlot i α) := by
      fin_cases i <;> simp [waveSlot,orient]
    rw [hneg,sub_neg_eq_add]
    by_cases hi : i = 1
    · subst i
      exact (h₃ p hp α q q' hα.2.2 hq.2.2 hq'.2.2 hq'').trans (lift _ _ hB₃' (norm_nonneg _) ht)
    exact (h₁ p hp α δ s q q' hd hα.1.2 hq.1.2 hq'.1.2 hs hq'').trans
      (lift _ _ hB₁' (by positivity) (hw hi))
  obtain ⟨hs,he,hq''⟩ := (show FrontAccuracy γ δ K p i α s ∧
    p' = spaceWave γ i α p ∧ signedFan γ p' q' = signedFan γ p q from ha)
  rw [he] at hq''
  rw [show orient true*α = α by simp [orient]]
  by_cases hi : i = 1
  · subst i
    exact (h₂ p hp α q q' hα.2.1 hq.2.1 hq'.2.1 hs.2.1 hq'').trans
      (lift _ _ hB₂' (norm_nonneg _) ht)
  have hmem : signedWave γ i α p ∈ L :=
    Or.inr ⟨(α,p),⟨abs_le.mp hs.2.2.1,hp⟩,rfl⟩
  exact (h₀ p α δ s q q' hd hα.1.1 hq.1.1 hq'.1.1 (grow_accuracy sub hs) hmem hq'').trans
    (lift _ _ hB₀' (by positivity) (hw hi))

theorem sharp_frame {γ : ℝ} (hg : 1 < γ) {K : Set Triple} (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ B : ℝ in atTop, ∀ i, SharpFor γ K i r B := by
  choose R hR H using sharp_one hg hK
  refine ⟨min (R 0) (min (R 1) (R 2)),lt_min (hR _) (lt_min (hR _) (hR _)),?_⟩
  refine eventually_all.mpr fun i => ?_
  have hr : min (R 0) (min (R 1) (R 2)) ≤ R i := by fin_cases i <;> simp
  filter_upwards [H i] with B h
  exact fun d p q p' q' α s δ hp hd hα hq hq' =>
    h d p q p' q' α s δ hp hd (hα.trans hr) (hq.trans hr) (hq'.trans hr)

end Glass.MixedGrid12

