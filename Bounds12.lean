import Train12
import Flight12
import Next.TrainBounds
open Set MeasureTheory Filter
open scoped ENNReal
namespace Glass.New12

private theorem right_window_maps :
    MapsTo (fun x : ℝ => x+3) (Ioo 0 1) (Ioo 0 4) := by
  intro x hx
  exact ⟨add_pos hx.1 (by norm_num : (0:ℝ) < 3), by linarith only [hx.2]⟩

theorem right_window_ae {P : ℝ → Prop} (h : ∀ᵐ x ∂dx 4, P x) :
    ∀ᵐ x ∂dx 1, P (x+3) :=
  ((measurePreserving_add_right volume (3:ℝ)).quasiMeasurePreserving.restrict
    right_window_maps).ae h

/-- Translation onto the rightmost unit of the observation interval contracts
the essential supremum, without requiring a measurable representative. -/
theorem right_window_amplitude {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    eLpNorm (fun x => f (x+3)) ∞ (dx 1) ≤ eLpNorm f ∞ (dx 4) := by
  have hm := measurePreserving_add_right volume (3:ℝ)
  have hle : (dx 1).map (fun x => x+3) ≤ dx 4 := by
    refine (Measure.map_mono (volume.restrict_mono_set right_window_maps.subset_preimage)
      hm.measurable).trans_eq ?_
    rw [← Measure.restrict_map hm.measurable measurableSet_Ioo, hm.map_eq]
    rfl
  have he : MeasurableEmbedding (fun x : ℝ => x+3) :=
    (Homeomorph.addRight (3:ℝ)).isClosedEmbedding.measurableEmbedding
  exact (he.eLpNorm_map_measure (g := f) (p := ∞) (μ := dx 1)).symm.trans_le
    (eLpNorm_mono_measure f hle)

private theorem right_window_variation {E : Type*} [MetricSpace E] (f : ℝ → E) :
    (⨅ g : {g : ℝ → E // (fun x => f (x+3)) =ᵐ[dx 1] g}, eVariationOn g.val (Ioo 0 1)) ≤
      ⨅ g : {g : ℝ → E // f =ᵐ[dx 4] g}, eVariationOn g.val (Ioo 0 4) := by
  apply le_iInf
  rintro ⟨g,hg⟩
  have he : (fun x => f (x+3)) =ᵐ[dx 1] (fun x => g (x+3)) :=
    right_window_ae (P := fun x => f x = g x) hg
  refine (iInf_le (fun u : {u : ℝ → E // (fun x => f (x+3)) =ᵐ[dx 1] u} =>
    eVariationOn u.val (Ioo 0 1)) ⟨fun x => g (x+3),he⟩).trans ?_
  exact eVariationOn.comp_le_of_monotoneOn g (fun x => x+3)
    (fun _ _ _ _ h => add_le_add_left h _) right_window_maps

theorem right_window_tv (f : Profile) : tv 1 (fun x => f (x+3)) ≤ tv 4 f :=
  right_window_variation f

theorem right_window_tv2 (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    tv2 1 (fun x => f (x+3)) ≤ tv2 4 f := right_window_variation f

theorem right_window_pair (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    eLpNorm (fun x => f (x+3)) ∞ (dx 1) + tv2 1 (fun x => f (x+3)) ≤
      eLpNorm f ∞ (dx 4) + tv2 4 f :=
  add_le_add (right_window_amplitude f) (right_window_tv2 f)

theorem right_window_near {p : State} {ρ : ℝ} {f : Profile} (h : Near 4 p ρ f) :
    Near 1 p ρ (fun x => f (x+3)) := by
  refine ⟨?_, (add_le_add (right_window_amplitude (fun x => f x - p))
    (right_window_tv f)).trans h.2⟩
  simpa only [show (4:ℝ)-3 = 1 by norm_num] using shifted_slice_integrable (by norm_num : (0:ℝ) ≤ 3) h.1


variable {γ b : ℝ} {n : ℕ} {w z : Fin n → ℝ} {f : Profile} {U : Path}

theorem train_trace (hg : 1 < γ)
    (hi : SliceEq 4 (U 0) (fun x => train γ b w z f (x-3))) :
    SliceEq 1 (fun y => U 0 (y+3)) f := by
  have ht := right_window_ae (P := fun x => U 0 x = train γ b w z f (x-3)) hi
  unfold SliceEq
  filter_upwards [ht,ae_restrict_mem measurableSet_Ioo] with y hy hm
  rw [hy, add_sub_cancel_right]
  exact (train_spec (b := b) hg w z f).1 y hm

/-- Restrict the actual increment representative, keeping its pointwise
amplitude and variation under the same joint budget. -/
theorem right_gain (hg : 1 < γ)
    (hi : SliceEq 4 (U 0) (fun x => train γ b w z f (x-3))) {t D : ℝ}
    (h : ∃ g : ℝ → ℝ, (fun y => entropy γ (U t y) - entropy γ (U 0 y)) =ᵐ[dx 4] g ∧
      (⨆ y ∈ Ioo (0:ℝ) 4, ENNReal.ofReal |g y|) + eVariationOn g (Ioo 0 4) ≤
        ENNReal.ofReal D) :
    ∃ g : ℝ → ℝ, (fun y => entropy γ (U t (y+3)) - entropy γ (f y)) =ᵐ[dx 1] g ∧
      (⨆ y ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |g y|) + eVariationOn g (Ioo 0 1) ≤
        ENNReal.ofReal D := by
  obtain ⟨g,he,hb⟩ := h
  have hm : MapsTo (fun y : ℝ => y+3) (Ioo 0 1) (Ioo 0 4) := by
    intro y hy
    exact ⟨add_pos hy.1 (by norm_num : (0:ℝ) < 3), by linarith only [hy.2]⟩
  have hv := eVariationOn.comp_le_of_monotoneOn g (fun y => y+3)
    (fun _ _ _ _ h => add_le_add_left h _) hm
  refine ⟨fun y => g (y+3), ?_, (add_le_add ?_ hv).trans hb⟩
  · have ht := train_trace hg hi
    unfold SliceEq at ht
    have ha := right_window_ae (P := fun y => entropy γ (U t y) - entropy γ (U 0 y) = g y) he
    filter_upwards [ht,ha] with y hy ha'
    simpa only [hy] using ha'
  · exact iSup_le fun y => iSup_le fun hy => le_iSup₂_of_le (y+3) (hm hy) le_rfl


/-- U uses the translated interval (0,4). The physical point x on the
original observation interval corresponds to x+3 on that interval. -/
def TrialBounds (γ b C : ℝ) (f : Profile) (U : Path) : Prop :=
  let p := reference γ
  let u := fun x => p2 γ (U 6 (x+3)) - p2 γ p
  SliceEq 1 (fun x => U 0 (x+3)) f ∧
  (∀ t ∈ Icc (0:ℝ) 6, Near 1 p (C*b) (fun x => U t (x+3))) ∧
  (∀ t ∈ Icc (0:ℝ) 6, ∃ g : ℝ → ℝ,
    (fun x => entropy γ (U t (x+3)) - entropy γ (f x)) =ᵐ[dx 1] g ∧
    (⨆ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |g x|) + eVariationOn g (Ioo 0 1) ≤
      ENNReal.ofReal (C*b^3)) ∧
  eLpNorm u ∞ (dx 1) + tv2 1 u ≤ ENNReal.ofReal (C*b^2)

theorem train_bounds {γ J Z : ℝ} (hg : 1 < γ) (hj : 1 ≤ J) (hz : 0 < Z) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < C ∧
    ∀ {n : ℕ} {c b : ℝ} {f : Profile} {U : Path} (h : TrainData n c b),
    let p := reference γ
    let g := fun x => train γ b h.w h.z f (x-3)
    let V := initialSize p (fun y => g (4*y))
    let A := initialSize (soundPair γ p) (fun y => soundPair γ (g (4*y)))
    0 < b → b ≤ η → c ≤ 1 → Near 1 p b f →
    SliceEq 4 (U 0) g → Budget 4 8 p (Z*b) U →
    IntervalTracking γ 4 (J*A) (J*V) U p → TrialBounds γ b C f U := by
  obtain ⟨ε,D,he,hD,hr⟩ := interval_passive hg hj
  obtain ⟨η,R,hη,hle,hR,hs⟩ := train_scales hg he
  let C := Z + D*R^3 + D*R^2
  refine ⟨η,C,hη,hle,by unfold C; positivity,?_⟩
  intro n c b f U h p g V A hb hb' hc hf hi hu ht
  obtain ⟨hne,hv,ha⟩ := hs h hb hb' hc hf
  have hv' : initialSize p (windowPath 4 U 0) = V :=
    window_size_congr (by norm_num : (0:ℝ) < 4) hi id p
  have ha' : initialSize (soundPair γ p) (soundPair γ ∘ windowPath 4 U 0) = A :=
    window_size_congr (by norm_num : (0:ℝ) < 4) hi (soundPair γ) (soundPair γ p)
  rw [← hv', ← ha'] at ht
  obtain ⟨_,_,_,h₂,h₃⟩ := hr (by norm_num : (0:ℝ) < 4) le_rfl U
    (near_slice_eq hne (EventuallyEq.symm hi)) ht
  have hA : A ∈ Icc 0 (R*b) := ha
  have hV : V ∈ Icc 0 (R*b) := hv
  have hsub : Icc (0:ℝ) 6 ⊆ Icc 0 8 := Icc_subset_Icc le_rfl (by norm_num)
  have hc₀ : Z ≤ C := by unfold C; linarith [show 0 ≤ D*R^3 by positivity, show 0 ≤ D*R^2 by positivity]
  have hc₂ : D*R^2 ≤ C := by unfold C; linarith [show 0 ≤ D*R^3 by positivity]
  have hc₃ : D*R^3 ≤ C := by unfold C; linarith [show 0 ≤ D*R^2 by positivity]
  refine ⟨train_trace hg hi,?_,?_,?_⟩
  · intro t hmem
    have hu' := right_window_near (hu.2 t (hsub hmem))
    exact ⟨hu'.1,hu'.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc₀ hb.le))⟩
  · intro t hmem
    have hinc := h₂ t (hsub hmem)
    rw [ha'] at hinc
    obtain ⟨v,heq,hm⟩ := right_gain hg hi hinc
    refine ⟨v,heq,hm.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.1 hA.2 3) hD.le).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc₃ (by positivity)
  rw [ha',hv'] at h₃
  refine (right_window_pair (fun x => p2 γ (U 6 x) - p2 γ p)).trans
    (h₃.trans (ENNReal.ofReal_le_ofReal ?_))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hA.2 hD.le) hV.2 hV.1 (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring : D*(R*b)*(R*b) = D*R^2*b^2))
    (mul_le_mul_of_nonneg_right hc₂ (sq_nonneg b))

end Glass.New12

