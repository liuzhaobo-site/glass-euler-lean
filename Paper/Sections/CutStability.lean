import Paper.Sections.EnvelopeSupport
import Paper.Sections.GapOrder

/-! §8.4. At fixed precision the positive-weight classes stabilize away
from finitely many limiting cut times. Truncate to the slab and keep its
endpoints exceptional. Multiple simultaneous cuts require no tie-breaking. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace Glass

variable {ι α : Type*} {L : ℕ} {w H s t : ℝ} {H₀ : ℝ → ℝ} {l : Filter α}

def cutTime (H w g : ℝ) := max 0 (min H ((1-g/w^4)/√w))

theorem cutTime_continuous (H w : ℝ) : Continuous (cutTime H w) := by
  unfold cutTime
  fun_prop

theorem cutTime_mem (hH : 0 ≤ H) (w g : ℝ) : cutTime H w g ∈ Icc 0 H :=
  ⟨le_max_left _ _,max_le hH (min_le_left _ _)⟩

def cutEvents (H w : ℝ) (g : ι → ι → ℝ) : Set ℝ :=
  insert 0 (insert H (range fun p : ι × ι => cutTime H w (g p.1 p.2)))

theorem finite_cutEvents [Finite ι] (H w : ℝ) (g : ι → ι → ℝ) :
    (cutEvents H w g).Finite :=
  ((finite_range (fun p : ι × ι => cutTime H w (g p.1 p.2))).insert H).insert 0

theorem cutTime_event (H w : ℝ) (g : ι → ι → ℝ) (i j : ι) :
    cutTime H w (g i j) ∈ cutEvents H w g :=
  Or.inr (Or.inr ⟨(i,j),rfl⟩)

section CutArray
variable [DecidableEq ι]

theorem cutArray_pos_iff_time (hc : IsCutProfile H₀) (hw : 0 < w)
    (ht : t ∈ Ico 0 H) (g : ι → ι → ℝ) (i j : ι) :
    0 < cutArray H₀ w g t i j ↔ i = j ∨ t < cutTime H w (g i j) := by
  by_cases h : i = j
  · simp [cutArray,h]
  rw [cutArray,ite_eq_right h,cutWeight_pos hc hw,or_iff_right h,cutTime,
    lt_max_iff,or_iff_right (not_lt.mpr ht.1),lt_min_iff,and_iff_right ht.2,
    lt_div_iff₀ (sqrt_pos.mpr hw),lt_sub_comm,div_lt_iff₀ (pow_pos hw 4),mul_comm (w^4)]

theorem cutArray_piece (hc : IsCutProfile H₀) (hw : 0 < w) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ H) {g : ι → ι → ℝ}
    (he : Disjoint (Ioo a b) (cutEvents H w g)) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (i j : ι) : 0 < cutArray H₀ w g s i j ↔ 0 < cutArray H₀ w g t i j := by
  rw [cutArray_pos_iff_time hc hw (show s ∈ Ico 0 H from ⟨ha.trans hs.1.le,hs.2.trans_le hb⟩),
    cutArray_pos_iff_time hc hw (show t ∈ Ico 0 H from ⟨ha.trans ht.1.le,ht.2.trans_le hb⟩)]
  rcases le_or_gt (cutTime H w (g i j)) a with h|h
  · simp only [not_lt.mpr (h.trans hs.1.le),not_lt.mpr (h.trans ht.1.le)]
  have hu : b ≤ cutTime H w (g i j) := le_of_not_gt fun hh =>
    Set.disjoint_left.mp he ⟨h,hh⟩ (cutTime_event H w g i j)
  simp only [hs.2.trans_le hu,ht.2.trans_le hu]

variable [Finite ι] {g : ι → ι → ℝ} {G : α → ι → ι → ℝ}

theorem cutArray_stable (hc : IsCutProfile H₀) (hw : 0 < w)
    (hg : ∀ i j, Tendsto (fun q => G q i j) l (𝓝 (g i j)))
    (ht : t ∈ Icc 0 H) (he : t ∉ cutEvents H w g) :
    ∀ᶠ q in l, ∀ i j, (0 < cutArray H₀ w (G q) t i j ↔ 0 < cutArray H₀ w g t i j) := by
  have ht' : t ∈ Ico 0 H := ⟨ht.1,lt_of_le_of_ne ht.2 (fun hh => he (Or.inr (Or.inl hh)))⟩
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have hu := ((cutTime_continuous H w).tendsto _).comp (hg i j)
  have hn : t ≠ cutTime H w (g i j) := fun hh => he (hh.symm ▸ cutTime_event H w g i j)
  rcases hn.lt_or_gt with h|h
  · filter_upwards [hu.eventually (lt_mem_nhds h)] with q hq
    have hq' : t < cutTime H w (G q i j) := hq
    simp only [cutArray_pos_iff_time hc hw ht',h,hq']
  · filter_upwards [hu.eventually (gt_mem_nhds h)] with q hq
    have hq' : cutTime H w (G q i j) < t := hq
    simp only [cutArray_pos_iff_time hc hw ht',not_lt.mpr h.le,not_lt.mpr hq'.le]

theorem cutArray_stable_ae (hc : IsCutProfile H₀) (hw : 0 < w) (H : ℝ)
    (hg : ∀ i j, Tendsto (fun q => G q i j) l (𝓝 (g i j))) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᶠ q in l, ∀ i j,
      (0 < cutArray H₀ w (G q) t i j ↔ 0 < cutArray H₀ w g t i j) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (finite_cutEvents H w g).countable.ae_notMem _] with t ht he
  exact cutArray_stable hc hw hg ht he

end CutArray

theorem groupWeight_stable_ae (hc : IsCutProfile H₀) (hw : 0 < w) (H : ℝ)
    {Z : α → Fin L → ℝ} {Y : Fin L → ℝ} (hz : Tendsto Z l (𝓝 Y)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᶠ q in l, ∀ i j,
      (0 < groupWeight H₀ w (Z q) t i j ↔ 0 < groupWeight H₀ w Y t i j) :=
  cutArray_stable_ae hc hw H (G := fun q => orderedGap (Z q)) (g := orderedGap Y)
    (fun i j => ((orderedGap_continuous i j).tendsto Y).comp hz)

theorem waveGroup_stable_ae (hc : IsCutProfile H₀) (hw : 0 < w)
    {A : α → TrialBand (Fin L) .a H} {a : TrialBand (Fin L) .a H}
    (hz : Tendsto (fun q i => (A q).X i 0) l (𝓝 (fun i => a.X i 0))) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᶠ q in l, ∀ i,
      (∀ j, 0 < groupWeight H₀ w (fun k => (A q).X k 0) t i j ↔
            0 < groupWeight H₀ w (fun k => a.X k 0) t i j) ∧
      waveGroup (A q) H₀ w t i = waveGroup a H₀ w t i := by
  filter_upwards [groupWeight_stable_ae hc hw H hz] with t ht
  filter_upwards [ht] with q hq i
  exact ⟨hq i,congrArg Subtype (funext fun j => propext (hq i j))⟩

/-- The sorting permutation itself may vary. Keep the original label when
comparing membership of its positive-weight class. -/
theorem sorted_group_stable_ae [Fintype ι] [DecidableEq ι]
    (hc : IsCutProfile H₀) (hw : 0 < w) (H : ℝ)
    {Z : α → ι → ℝ} {Y : ι → ℝ} (hz : Tendsto Z l (𝓝 Y))
    (σ : α → Fin L ≃ ι) (ρ : Fin L ≃ ι)
    (hs : ∀ q, Monotone (Z q ∘ σ q)) (hr : Monotone (Y ∘ ρ)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᶠ q in l, ∀ i j,
      (0 < groupWeight H₀ w (Z q ∘ σ q) t ((σ q).symm i) ((σ q).symm j) ↔
        0 < groupWeight H₀ w (Y ∘ ρ) t (ρ.symm i) (ρ.symm j)) := by
  have ht := cutArray_stable_ae hc hw H (G := fun q => orderFreeGap (Z q))
    (g := orderFreeGap Y) (fun i j => ((orderFreeGap_continuous i j).tendsto Y).comp hz)
  filter_upwards [ht] with t hu
  filter_upwards [hu] with q hq i j
  rw [← orderFreeWeight_eq_groupWeight H₀ w t _ _ (hs q),
    ← orderFreeWeight_eq_groupWeight H₀ w t _ _ hr,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact hq i j

end Glass
