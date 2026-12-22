import Paper.Sections.TraceIdentity
import Paper.Sections.JoinBudget
import Paper.Main

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace Glass

variable {L T S γ ρ : ℝ} {U V : Path} {p q : State} {φ : Test} {E Q : State → ℝ}

private theorem join_weak (hT : 0 < T) (hS : 0 < S) (_hp : IsTest L (T+S) φ)
    (hi : IntegrableOn (weakFn U E Q φ) (strip L T))
    (hj : IntegrableOn (weakFn V E Q (shiftTest T φ)) (strip L S)) :
    weak L (T+S) (joinPath U V T) E Q φ =
      weak L T U E Q φ + weak L S V E Q (shiftTest T φ) := by
  let F := weakFn (joinPath U V T) E Q φ
  let G := weakFn (fun t => V (t-T)) E Q φ
  let A := Ico T (T+S) ×ˢ Ioo 0 L
  have hmeas : volume.restrict A = volume.restrict (Ioo T (T+S) ×ˢ Ioo 0 L) := by
    unfold A
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← restrict_Ioo_eq_restrict_Ico,
      Measure.prod_restrict]
  have he : F =ᵐ[volume.restrict (strip L T)] weakFn U E Q φ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (strip L T) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    simp only [F,weakFn,joinPath,ite_eq_left hz.1.2.le]
  have hf : F =ᵐ[volume.restrict A] G := by
    rw [hmeas]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    simp only [F,G,weakFn,joinPath,ite_eq_right (not_le.mpr hz.1.1)]
  obtain ⟨hgi,hge⟩ := weak_shift hj
  have hj' : IntegrableOn G A := by
    unfold IntegrableOn
    rw [hmeas]
    exact hgi
  have hg : (∫ z in A, G z) = weak L S V E Q (shiftTest T φ) := by
    rw [hmeas]
    exact hge
  have hd : Disjoint (strip L T) A :=
    disjoint_left.mpr fun _ hx hy => (not_lt.mpr hy.1.1) hx.1.2
  have hs : strip L (T+S) = strip L T ∪ A := by
    unfold strip A
    rw [← union_prod,Ioo_union_Ico_eq_Ioo hT (le_add_of_nonneg_right hS.le)]
  change (∫ z in strip L (T+S), F z) = (∫ z in strip L T, weakFn U E Q φ z) + _
  rw [hs, setIntegral_union hd (measurableSet_Ico.prod measurableSet_Ioo)
    (hi.congr_fun_ae he.symm) (hj'.congr_fun_ae hf.symm), integral_congr_ae he,
    integral_congr_ae hf, hg]

private theorem join_terms (hp : IsTest L (T+S) φ) (he : SliceEq L (U T) (V 0))
    (E : State → ℝ) :
    sectionValue L U E φ 0 = 0 ∧ sectionValue L V E (shiftTest T φ) S = 0 ∧
      sectionValue L U E φ T = sectionValue L V E (shiftTest T φ) 0 := by
  have hz (x : ℝ) : φ (0,x) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl (0:ℝ)) (hp.2.2 h).1.1)
  have hr (x : ℝ) : φ (S+T,x) = 0 := image_eq_zero_of_notMem_tsupport (by
    intro h
    have hi : S+T < T+S := (hp.2.2 h).1.2
    linarith)
  refine ⟨by simp [sectionValue,hz], ?_, ?_⟩
  · simp [sectionValue,shiftTest,Prod.mk_add_mk,hr]
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    simp [shiftTest,hx,Prod.mk_add_mk]

theorem join_admissible (hg : 1 < γ) (hT : 0 < T) (hS : 0 < S)
    (hu : Admissible γ L T U) (hv : Admissible γ L S V)
    (cu : TimeContinuous L T U) (cv : TimeContinuous L S V) (he : SliceEq L (U T) (V 0)) :
    Admissible γ L (T+S) (joinPath U V T) := by
  have hs {φ : Test} (hp : IsTest L (T+S) φ) : tsupport φ ⊆ univ ×ˢ Ioo 0 L :=
    fun _ hx => ⟨mem_univ _, (hp.2.2 hx).2⟩
  refine ⟨join_measurable hu hv, join_compact hu hv, ?_, ?_⟩
  · intro i φ hp
    obtain ⟨hφ,hc,hx⟩ := shiftTest_valid hp
    obtain ⟨hi,hu'⟩ := trace_conservation hg hT hu cu i hp.1 hp.2.1 (hs hp)
    obtain ⟨hj,hv'⟩ := trace_conservation hg hS hv cv i hφ hc hx
    obtain ⟨hz,hr,hm⟩ := join_terms hp he (fun u => u i)
    rw [join_weak hT hS hp hi hj, ← hu', ← hv', hz, hr, hm]
    ring
  · intro E Q hq φ hp hn
    obtain ⟨hφ,hc,hx⟩ := shiftTest_valid hp
    obtain ⟨hi,hu'⟩ := trace_entropy hg hT hu cu hq hp.1 hp.2.1 (hs hp) hn
    obtain ⟨hj,hv'⟩ := trace_entropy hg hS hv cv hq hφ hc hx (fun _ => hn _)
    obtain ⟨hz,hr,hm⟩ := join_terms hp he E
    rw [join_weak hT hS hp hi hj]
    apply le_trans _ (add_le_add hu' hv')
    rw [hz,hr,hm]
    linarith

theorem concatenate (hg : 1 < γ) (hT : 0 < T) (hS : 0 < S)
    (hu : Admissible γ L T U) (hv : Admissible γ L S V)
    (bu : Budget L T p ρ U) (bv : Budget L S p ρ V)
    (he : SliceEq L (U T) (V 0)) :
    Admissible γ L (T+S) (joinPath U V T) ∧ Budget L (T+S) p ρ (joinPath U V T) :=
  ⟨join_admissible hg hT hS hu hv bu.1 bv.1 he, join_budget bu bv hT hS he⟩

end Glass

