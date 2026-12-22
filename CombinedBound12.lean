import TracedStitch12
import Grid12
import Paper.Sections.TimeLip
import Paper.Sections.NearRep

/-! Uniform estimates across the moving front. The incoming representative
is only used on the left of the cut, including the single interface point. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology ENNReal
namespace Glass.Green12
open New12 New12.Trains FinishStrip12 IncidentStrip12 ForwardGrid

def cutPoint (γ b a t : ℝ) := 1-(t-(a+6))*chi γ b

variable {γ b a c C : ℝ} {n : ℕ} {u : Fin (n+1) → ℝ × ℝ} {Q V S : CellMeans n}
    {q v : Tilt.Plane → ℝ} {U : Path}

theorem cut_lt (hg : 1 < γ) (b a t x : ℝ) :
    cutPoint γ b a t < x ↔ a+(6+(1-x)/chi γ b) < t := by
  unfold cutPoint
  rw [show a+(6+(1-x)/chi γ b) < t ↔ (1-x)/chi γ b < t-(a+6) by constructor <;> intro h <;> linarith,
      div_lt_iff₀ (chi_pos hg b)]
  constructor <;> intro h <;> linarith

theorem after_cut (hg : 1 < γ) {x t : ℝ} (h : cutPoint γ b a t ≤ x) :
    6 + d γ b * (1-x) ≤ t-a := by
  unfold cutPoint at h
  rw [show d γ b*(1-x) = (1-x)/chi γ b by unfold d; ring]
  have := (div_le_iff₀ (chi_pos hg b)).mpr (show 1-x ≤ (t-(a+6))*chi γ b by linarith)
  linarith

theorem joined_cut (hg : 1 < γ) (hb : 0 < b) (ha : 0 ≤ a) (U : Path)
    (q v : Tilt.Plane → ℝ) (S : CellMeans n) (t x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    joined γ b a U q v S t x =
      if cutPoint γ b a t < x then field γ q v S (t-a) x else U (min t (a+8)) x := by
  rw [restored]
  simp only [← cut_lt hg]
  split
  · rfl
  next h =>
    have he := (bounds hg hb a ha x (Ioo_subset_Icc_self hx)).2
    rw [show line (a+6) (d γ b) x = a+(6+(1-x)/chi γ b) by unfold line d; ring] at he
    have := le_of_not_gt (mt (cut_lt hg b a t x).mpr h)
    rw [min_eq_left (by linarith : t ≤ a+8)]

theorem joined_meas (g : MatchedGrid γ b c u Q V S) (H : Finished γ b C Q V S q v)
    (ha : 0 ≤ a) (hu : Admissible γ 1 (a+8) U) :
    StripMeasurable 1 (a+12) (joined γ b a U q v S) := by
  let P := {z | 0 < gap (a+6) (d γ b) z}
  have hm : MeasurableSet P := measurableSet_lt measurable_const (gap_smooth _ _).continuous.measurable
  have hs : MeasurableSet (strip 1 (a+12)) := measurableSet_Ioo.prod measurableSet_Ioo
  unfold StripMeasurable
  rw [← inter_union_compl (strip 1 (a+12)) P, aestronglyMeasurable_union_iff]
  constructor
  · have hc := (continued_rear g H ha).cont
    have ht : strip 1 (a+12) ∩ P ⊆ Rect (a+12) :=
      fun _ hz => ⟨Ioo_subset_Icc_self hz.1.1,Ioo_subset_Icc_self hz.1.2⟩
    apply ((hc.mono ht).aestronglyMeasurable (hs.inter hm)).congr
    filter_upwards [ae_restrict_mem (hs.inter hm)] with z hz
    exact (ite_eq_left (show 0 < gap (a+6) (d γ b) z from hz.2)).symm
  have ht : strip 1 (a+12) ∩ Pᶜ ⊆ strip 1 (a+8) := by
    intro z hz
    have h := (bounds g.gas g.strength a ha z.2 (Ioo_subset_Icc_self hz.1.2)).2
    have hj : z.1 ≤ line (a+6) (d γ b) z.2 := le_of_not_gt fun he => hz.2 (sub_pos.mpr he)
    exact ⟨⟨hz.1.1.1,by linarith⟩,hz.1.2⟩
  apply (hu.1.mono_measure (Measure.restrict_mono_set volume ht)).congr
  filter_upwards [ae_restrict_mem (hs.inter hm.compl)] with z hz
  exact (ite_eq_right (show ¬ 0 < gap (a+6) (d γ b) z from hz.2)).symm

private theorem variation_join {p : State} {f g : Profile} {l A B D E : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hf : ∀ x, ‖f x - p‖ ≤ A)
    (hg : ∀ x ∈ Ioo (0:ℝ) 1, l < x → ‖g x - p‖ ≤ B)
    (hv : eVariationOn f (Ioo 0 1) ≤ ENNReal.ofReal D)
    (hw : l ≤ 1 → eVariationOn g (Icc (max 0 l) 1) ≤ ENNReal.ofReal E) :
    eVariationOn (fun x => if l < x then g x else f x) (Ioo 0 1) ≤
      ENNReal.ofReal (D + (A+B) + E) := by
  let w := fun x => if l < x then g x else f x
  let J := Ioo (0:ℝ) 1
  let L := J ∩ Iic l
  let R := J ∩ Ioi l
  have hL : eVariationOn w L ≤ ENNReal.ofReal D := by
    have he : EqOn w f L := fun x hx => ite_eq_right (not_lt.mpr hx.2)
    exact (eVariationOn.congr he).le.trans ((eVariationOn.mono _ inter_subset_left).trans hv)
  by_cases h : l ≤ 1
  swap
  · have he : J ⊆ L := fun x hx => ⟨hx,hx.2.le.trans (le_of_not_ge h)⟩
    exact (eVariationOn.mono w he).trans (hL.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hR : eVariationOn w R ≤ ENNReal.ofReal E := by
    have he : EqOn w g R := fun x hx => ite_eq_left hx.2
    have hi : R ⊆ Icc (max 0 l) 1 :=
      fun _ hx => ⟨max_le hx.1.1.le (le_of_lt hx.2),hx.1.2.le⟩
    exact (eVariationOn.congr he).le.trans ((eVariationOn.mono _ hi).trans (hw h))
  refine iSup_le fun ⟨n,⟨u,hu,hs⟩⟩ => ?_
  let s := u '' Iic n
  have hs' : s ⊆ J := by rintro _ ⟨i,_,rfl⟩; exact hs i
  have hfin : s.Finite := (finite_Iic n).image u
  refine le_trans ?_ (show eVariationOn w s ≤ ENNReal.ofReal (D+(A+B)+E) from ?_)
  · unfold s
    rw [eVariationOn.image_range_of_monotone w hu]
    exact Finset.sum_le_sum fun i _ => (edist_comm _ _).le
  by_cases h₁ : (s ∩ L).Nonempty
  swap
  · have hi : s ⊆ R := fun x hx => ⟨hs' hx,mem_Ioi.mpr <| lt_of_not_ge fun hn => h₁ ⟨x,hx,hs' hx,hn⟩⟩
    exact (eVariationOn.mono _ hi).trans (hR.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  by_cases h₂ : (s ∩ R).Nonempty
  swap
  · have hi : s ⊆ L := fun x hx => ⟨hs' hx,mem_Iic.mpr <| le_of_not_gt fun hn => h₂ ⟨x,hx,hs' hx,hn⟩⟩
    exact (eVariationOn.mono _ hi).trans (hL.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  obtain ⟨x,hx⟩ := (hfin.inter_of_left L).isCompact.exists_isGreatest h₁
  obtain ⟨y,hy⟩ := (hfin.inter_of_left R).isCompact.exists_isLeast h₂
  have hl : x ≤ l := hx.1.2.2
  have hr : l < y := hy.1.2.2
  have hi : s ⊆ (s ∩ L) ∪ (s ∩ R) := by
    intro z hz
    exact (le_or_gt z l).imp (fun h => ⟨hz,hs' hz,h⟩) (fun h => ⟨hz,hs' hz,h⟩)
  refine (eVariationOn.mono _ hi).trans ?_
  rw [eVariationOn.union' w hx hy (hl.trans hr.le),
    ENNReal.ofReal_add (by positivity) hE,ENNReal.ofReal_add hD (by positivity)]
  refine add_le_add (add_le_add ((eVariationOn.mono _ inter_subset_right).trans hL) ?_)
    ((eVariationOn.mono _ inter_subset_right).trans hR)
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  simp only [w,ite_eq_right hl.not_gt,ite_eq_left hr]
  exact (dist_triangle_right _ _ p).trans (by rw [dist_eq_norm_sub,dist_eq_norm_sub]; exact add_le_add (hf x) (hg y hy.1.2.1 hr))


theorem clip_mem {t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc 0 (a+12)) :
    min t (a+8) ∈ Icc 0 (a+8) := ⟨le_min ht.1 (by linarith),min_le_right _ _⟩

set_option maxHeartbeats 420000 in
theorem joined_near {A B t : ℝ} (g : MatchedGrid γ b c u Q V S)
    (H : Finished γ b C Q V S q v) (ha : 0 ≤ a) (hC : 0 < C) (hA : 0 < A)
    (hB : 0 ≤ B) (hu : Budget 1 (a+8) (reference γ) A U)
    (hv : ∀ p ∈ Tilt.strip 1 1 6 14 (d γ b) (r γ b),
      ‖field γ q v S p.2 p.1 - reference γ‖ ≤ B) (ht : t ∈ Icc 0 (a+12)) :
    Near 1 (reference γ) (4*A+2*B+C*b^6) (joined γ b a U q v S t) := by
  obtain ⟨f,he,D,hD,hD',hf,hf'⟩ := near_rep hA hA (hu.2 _ (clip_mem ha ht))
  let w := fun x => if cutPoint γ b a t < x then field γ q v S (t-a) x else f x
  have ht' : t-a ≤ 12 := by linarith [ht.2]
  have hright (x) (hx : x ∈ Ioo (0:ℝ) 1) (h : cutPoint γ b a t < x) :
      ‖field γ q v S (t-a) x - reference γ‖ ≤ B :=
    hv (x,t-a) (inside g le_rfl hx.2.le (after_cut g.gas h.le) ht')
  have hr : eVariationOn w (Ioo 0 1) ≤ ENNReal.ofReal (2*A+(A+B)+C*b^6) := by
    refine variation_join (f := f) (g := field γ q v S (t-a)) (l := cutPoint γ b a t) hA.le hB (by positivity) (by positivity)
      (fun x => (hf x).trans hD') hright (hf'.trans (ENNReal.ofReal_le_ofReal (by linarith))) ?_
    intro hl
    exact (H.spatial (max_le zero_le_one hl) le_rfl (after_cut g.gas (le_max_right 0 (cutPoint γ b a t))) ht').2
  have hi : Integrable w (dx 1) := bv_unit_integrable (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr)
  have hw : SliceEq 1 w (joined γ b a U q v S t) := by
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with x hx h
    rw [joined_cut g.gas g.strength ha U q v S t x h,hx]
  refine near_slice_eq ⟨hi,?_⟩ hw
  have hn : eLpNorm (fun x => w x - reference γ) ∞ (dx 1) ≤ ENNReal.ofReal (A+B) := by
    rw [eLpNorm_exponent_top (f := fun x => w x - reference γ) (hi.aestronglyMeasurable.sub aestronglyMeasurable_const)]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    unfold w
    split
    · next h => exact (hright x hx h).trans (le_add_of_nonneg_left hA.le)
    exact (hf x).trans (hD'.trans (le_add_of_nonneg_right hB))
  refine (add_le_add hn (show tv 1 w ≤ _ from iInf_le_of_le ⟨w,EventuallyEq.rfl⟩ hr)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem joined_entropy {D E : ℝ} (g : MatchedGrid γ b c u Q V S) (ha : 0 ≤ a)
    (hDE : D ≤ E) (hu : EntropyBudget γ 1 (a+8) (reference γ) D U)
    (hv : ∀ p ∈ Tilt.strip 1 1 6 14 (d γ b) (r γ b),
      |entropy γ (field γ q v S p.2 p.1) - entropy γ (reference γ)| ≤ E) :
    EntropyBudget γ 1 (a+12) (reference γ) E (joined γ b a U q v S) := by
  intro t ht
  filter_upwards [hu _ (clip_mem ha ht),ae_restrict_mem measurableSet_Ioo] with x hx h
  rw [joined_cut g.gas g.strength ha U q v S t x h]
  split
  · next hh => exact hv (x,t-a) (inside g le_rfl h.2.le (after_cut g.gas hh.le) (by linarith [ht.2]))
  exact hx.trans hDE

end Glass.Green12
