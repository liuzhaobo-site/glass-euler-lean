import Paper.Sections.EntryLeaf
import Paper.Sections.FixedBalances
import Paper.Sections.TrialRun

/-! §9.1. At a fixed point, compensator mass at first entry can be
paid for with charges to entered leaves only. A leaf which never enters
contributes zero on both sides. -/
open Set MeasureTheory Filter
open scoped Classical
namespace Glass

variable {γ H h B V : ℝ} {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {a : TrialBand (Fin L) .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook (Fin L) κ ν} {J : Finset (Fin L)}
    {H₀ : ℝ → ℝ} {w : ℝ} {inside : Fin L → ℝ → Prop}

theorem BookTrial.entry_charge (ht : BookTrial a d k P h B)
    (hs : TrialBand.BandBounds a d k V) (hh : 0 < h) (hB : 0 ≤ B)
    (he : EntrySystem H (groupWeight H₀ w (fun i => a.X i 0)) inside)
    (l : Fin L) (hf : a.m l 0 = compUpdate P H l) :
    let p := groupWeight H₀ w (fun i => a.X i 0)
    entryLeaf a H₀ w inside l ≤ ∫ s in Icc 0 H, ∫ x,
      if Entered p inside l s then (P s x).charge l else 0 := by
  intro p
  have hH := right_mem_Icc.mpr he.nonneg
  by_cases hen : Entered p inside l H
  · let u := firstEntry H p inside l
    have hu : u ∈ Icc 0 H := (he.first_least hH hen).1.1
    have hleaf : entryLeaf a H₀ w inside l = a.m l u := ite_eq_left hen
    rw [hleaf]
    refine ((ht.fixed hs he.nonneg hh hB l hf).2 u hu).2.2.trans ?_
    rw [ht.future l hu]
    apply le_of_eq
    have hsub : Icc u H ⊆ Icc 0 H := Icc_subset_Icc_left hu.1
    rw [← inter_eq_self_of_subset_right hsub,← setIntegral_indicator measurableSet_Icc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hmem
    by_cases hin : Entered p inside l s
    · have hsu : s ∈ Icc u H := ⟨(he.entered_iff hen hmem).mp hin,hmem.2⟩
      simp only [indicator_of_mem hsu,debit,indicator_of_mem hmem,ite_eq_left hin]
    have hsu : s ∉ Icc u H := fun h' => hin ((he.entered_iff hen hmem).mpr h'.1)
    simp only [indicator_of_notMem hsu,ite_eq_right hin,integral_zero]
  have hleaf : entryLeaf a H₀ w inside l = 0 := ite_eq_right hen
  rw [hleaf]
  apply le_of_eq
  symm
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
  have hn : ¬ Entered p inside l s := fun h' => hen (he.entered_later hs' hH hs'.2 h')
  simp only [ite_eq_right hn,integral_zero,Pi.zero_apply]

theorem BookTrial.entry_charge_integrable (ht : BookTrial a d k P h B)
    (he : EntrySystem H (groupWeight H₀ w (fun i => a.X i 0)) inside)
    (l : Fin L) :
    let p := groupWeight H₀ w (fun i => a.X i 0)
    IntegrableOn (fun s => ∫ x, if Entered p inside l s then (P s x).charge l else 0)
      (Icc 0 H) := by
  intro p
  apply ((ht.charge_integrable l).integral_prod_left.indicator
    (he.entered_closed l).measurableSet).congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  by_cases hen : Entered p inside l s
  · rw [indicator_of_mem (show s ∈ {s ∈ Icc 0 H | Entered p inside l s} from ⟨hs,hen⟩)]
    simp only [ite_eq_left hen]
  rw [indicator_of_notMem (show s ∉ {s ∈ Icc 0 H | Entered p inside l s}
    from fun h' => hen h'.2)]
  simp only [ite_eq_right hen,integral_zero]

theorem BookTrial.entry_charge_sum (ht : BookTrial a d k P h B)
    (hs : TrialBand.BandBounds a d k V) (hh : 0 < h) (hB : 0 ≤ B)
    (he : EntrySystem H (groupWeight H₀ w (fun i => a.X i 0)) inside)
    (hf : ∀ l ∈ J, a.m l 0 = compUpdate P H l) :
    let p := groupWeight H₀ w (fun i => a.X i 0)
    (∑ l ∈ J, entryLeaf a H₀ w inside l) ≤ ∫ s in Icc 0 H, ∫ x,
      ∑ l ∈ J, if Entered p inside l s then (P s x).charge l else 0 := by
  intro p
  refine (Finset.sum_le_sum (s := J) fun l hl =>
    ht.entry_charge hs hh hB he l (hf l hl)).trans_eq ?_
  rw [← integral_finsetSum J (fun l _ => ht.entry_charge_integrable he l)]
  apply integral_congr_ae
  have hi : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ l, Integrable (fun x => (P s x).charge l) :=
    ae_all_iff.mpr fun l => (ht.charge_integrable l).prod_right_ae
  filter_upwards [hi] with s hsi
  symm
  refine integral_finsetSum J (fun l _ => ?_)
  by_cases h : Entered p inside l s
  · simpa only [ite_eq_left h] using hsi l
  simp only [ite_eq_right h]
  exact integrable_zero _ _ _

theorem inside_compensator (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν α : Type} [Fintype κ] [Fintype ν] [Fintype α] {L n : ℕ}
      {F : TrialRun (Fin L) κ ν α n H} {J : Finset (Fin L)} {z : Slot J n α}
      {H₀ : ℝ → ℝ} {w : ℝ} {inside : Fin L → ℝ → Prop},
      F.Valid γ (reference γ) c b → F.Initial J z → F.update J c b = z →
      let p := groupWeight H₀ w (fun i => F.a.X i 0)
      EntrySystem H p inside →
      (∀ l ∈ J, entryLeaf F.a H₀ w inside l ≤ ∫ s in Icc 0 H, ∫ x,
        if Entered p inside l s then (F.P s x).charge l else 0) ∧
      (∑ l ∈ J, entryLeaf F.a H₀ w inside l) ≤ ∫ s in Icc 0 H, ∫ x,
        ∑ l ∈ J, if Entered p inside l s then (F.P s x).charge l else 0 := by
  obtain ⟨η,B,hη,hB,hu⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  have hh : 0 < stateMatrix γ (reference γ) 0 0 := Real.exp_pos _
  refine ⟨min 1 (η/11),by positivity,?_⟩
  intro b hb c hc κ ν α _ _ _ L n F J z H₀ w inside hv hi hz p he
  obtain ⟨hb₁,hη'⟩ := le_min_iff.mp hb.2
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc.2).2
  norm_num at h₀
  obtain ⟨data,_⟩ := MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk
  obtain ⟨ht,hs,_⟩ := hu (11*b) ⟨by linarith only [hb.1],by linarith only [hη']⟩
    hv.motion data hv.eq h₀
  have hf := (F.fixed z hi hz).2.1
  exact ⟨fun l hl => ht.entry_charge hs.bands hh hB.le he l (hf l hl),
    ht.entry_charge_sum hs.bands hh hB.le he hf⟩

end Glass
