import Paper.Sections.EntryLeaf
import Paper.Sections.EachCharge

/-! §9.1. At a KD charge after group entry, all earlier AD production for
the same stationary label comes from groups that had already entered. -/
noncomputable section
open MeasureTheory Set Real
open scoped Classical

namespace Glass

theorem entryPsi_right {σ : Type} [Fintype σ] [Nonempty σ] (D : σ → ℝ → ℝ)
    (H t : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    entryPsi D H t y ≤ entryPsi D H t x := by
  apply le_entryPsi
  intro i
  apply (entryPsi_le D H t y i).trans
  have hh : max (y-D i t) 0 ≤ max (x-D i t) 0 + (y-x) := by
    apply max_le
    · linarith only [le_max_left (x-D i t) 0]
    · linarith only [le_max_right (x-D i t) 0,hxy]
  linarith only [hxy,hh]

variable {L : ℕ} {H w s x v y h B C V : ℝ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {a : TrialBand (Fin L) .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook (Fin L) κ ν} {c : ν → ℝ} {J : Finset (Fin L)} {O : Finset κ}
    {H₀ φ : ℝ → ℝ} {S : Finset κ} [Nonempty (↥S)] {j : ℕ}
    {r : ν} {i m : κ} {l : Fin L}

def insideSource (P : ℝ → ℝ → CrossingBook (Fin L) κ ν) (p : ℝ → Fin L → Fin L → ℝ)
    (inside : Fin L → ℝ → Prop) (r : ν) (v y : ℝ) :=
  if (P v y).dest = r then
    ∑ l, if Entered p inside l v then ∑ m, (P v y).yad l m else 0
  else 0

namespace MeshPlan

theorem inside_supply (hm : MeshPlan a d k P c J O φ w)
    (hc : IsCutProfile H₀) (hg : SharedSpeed a H₀ w)
    (hr : RoutedRow a d k P c J w h B s x) (hs : s ∈ Icc 0 H)
    (hkd : (P s x).kd r i ≠ 0)
    (hin : Entered (groupWeight H₀ w (fun i => a.X i 0))
      (waveInside (fun k : S => d.X k) H j a.X) ((P s x).payer r) s)
    (hr' : RoutedRow a d k P c J w h B v y) (hv : v ∈ Icc 0 s)
    (hdest : (P v y).dest = r) (had : (P v y).yad l m ≠ 0) :
    ∀ z, 0 < groupWeight H₀ w (fun i => a.X i 0) v l z →
      a.X ((P s x).payer r) s < a.X z v ∧ waveInside (fun k : S => d.X k) H j a.X z v := by
  intro z hp
  obtain ⟨_,_,hx,_,hnear⟩ := hm.each_charge hr hs r i hkd
  obtain ⟨hy,_,_,_,_,he⟩ := hr'
  have hv' : v ∈ Icc 0 H := Icc_subset_Icc_right hs.2 hv
  have hxy := hnear v y hy hdest (fun hz => had (hz.1 l m).2)
  have hq := ((he.ad l m).inputs_pos (Or.inl rfl) (a.density_pos hv' y l)
    (d.density_pos hv' y m) (Or.inr had)).1
  obtain ⟨_,hφ⟩ := a.active l hv' hq
  rw [(hm.left l).2] at hφ
  have hloc : |y-a.X l v| < w^5 :=
    lt_of_not_ge fun hh => hφ (leafShape_zero hm.kernel (pow_pos hm.small.1 5) hh)
  have hdist := a.group_distance hc hm.small.1 hv' hg.1 hg.2.1 hp (hg.2.2 l z)
  obtain ⟨hw,hw'⟩ := hm.small
  have hsqrt : 4*w ≤ √w := Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left hw' hw.le])
  have hw5 : w^5 ≤ w := pow_le_of_le_one hw.le (by linarith) (by decide)
  have hright : a.X ((P s x).payer r) s < a.X z v := by
    linarith only [hw,hsqrt,hw5,(abs_le.mp hx).1,(abs_le.mp hxy).2,(abs_lt.mp hloc).2,
      (abs_le.mp hdist).1]
  have hsys := wave_entry_system (j := j) (K := fun k : S => d.A k) (D := fun k : S => d.X k)
    (hs.1.trans hs.2) hc hw (fun k => d.lip k) (fun k => (hm.right k).1)
    a.lip (fun l => (hm.left l).1)
  have hi := hin _ ((hsys.equiv s hs).refl _)
  have ht := (entryPsi_acoustic (D := fun k : S => d.X k) (L := fun k : S => d.A k)
    (a.lip z) (hm.left z).1 (fun k => d.lip k) (fun k => (hm.right k).1)).1 (a.X z v) hv' hs hv.2
  exact ⟨hright,hi.imp_right fun h => ht.trans ((entryPsi_right _ _ _ hright.le).trans h)⟩

theorem source_inside (hm : MeshPlan a d k P c J O φ w)
    (hc : IsCutProfile H₀) (hg : SharedSpeed a H₀ w)
    (hr : RoutedRow a d k P c J w h B s x) (hs : s ∈ Icc 0 H)
    (hkd : (P s x).kd r i ≠ 0)
    (hin : Entered (groupWeight H₀ w (fun i => a.X i 0))
      (waveInside (fun k : S => d.X k) H j a.X) ((P s x).payer r) s)
    (hr' : RoutedRow a d k P c J w h B v y) (hv : v ∈ Icc 0 s) :
    (P v y).source r = insideSource P (groupWeight H₀ w (fun i => a.X i 0))
      (waveInside (fun k : S => d.X k) H j a.X) r v y := by
  unfold CrossingBook.source insideSource
  split
  · rename_i hdest
    refine Finset.sum_congr rfl fun l _ => ?_
    split
    · exact rfl
    · rename_i hn
      refine Finset.sum_eq_zero fun m _ => ?_
      by_contra had
      exact hn (fun z hz => (hm.inside_supply hc hg hr hs hkd hin hr' hv hdest had z hz).2)
  · exact rfl

theorem stationaryBirth_inside (hm : MeshPlan a d k P c J O φ w)
    (ht : BookTrial a d k P h B)
    (hc : IsCutProfile H₀) (hg : SharedSpeed a H₀ w)
    (hr : RoutedRow a d k P c J w h B s x) (hs : s ∈ Icc 0 H)
    (hkd : (P s x).kd r i ≠ 0)
    (hin : Entered (groupWeight H₀ w (fun i => a.X i 0))
      (waveInside (fun k : S => d.X k) H j a.X) ((P s x).payer r) s) :
    ∀ᵐ v ∂volume.restrict (Icc 0 s), stationaryBirth P r v =
      ∫ y, insideSource P (groupWeight H₀ w (fun i => a.X i 0))
        (waveInside (fun k : S => d.X k) H j a.X) r v y := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) (hm.good ht)] with v hv hr'
  exact integral_congr_ae (hr'.mono fun y hy => hm.source_inside hc hg hr hs hkd hin hy hv)

theorem mass_inside (hm : MeshPlan a d k P c J O φ w)
    (ht : BookTrial a d k P h B) (hk : StationaryFactors k P C V)
    (hc : IsCutProfile H₀) (hg : SharedSpeed a H₀ w)
    (hr : RoutedRow a d k P c J w h B s x) (hs : s ∈ Icc 0 H)
    (hkd : (P s x).kd r i ≠ 0)
    (hin : Entered (groupWeight H₀ w (fun i => a.X i 0))
      (waveInside (fun k : S => d.X k) H j a.X) ((P s x).payer r) s) :
    k.m r s = ∫ v in (0:ℝ)..s, exp (∫ y in v..s, stationaryExponent k P r y) *
      (∫ y, insideSource P (groupWeight H₀ w (fun i => a.X i 0))
        (waveInside (fun k : S => d.X k) H j a.X) r v y) := by
  have he := (hk r 0 s le_rfl hs.1 hs.2).1
  rw [(hm.stationary r).1,mul_zero,zero_add] at he
  rw [he,intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le hs.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    (hm.stationaryBirth_inside ht hc hg hr hs hkd hin)] with v hv
  rw [hv]

end MeshPlan
end Glass
