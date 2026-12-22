import Paper.Sections.HitMap
import Paper.Sections.CellMax
import Paper.Sections.SpeedCorrection
import Paper.Sections.PrincipalPassage

/-! §9.1. Meeting a dyadic target along the actual principal trajectory.
The location update is evaluated at the moving time, including for paths
with corners. The time error bound is uniform in the generation index. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped NNReal Topology Matrix.Norms.Operator
namespace Glass
variable {H y : ℝ} {j : ℕ} {Y : ℝ → ℝ} {K : ℝ≥0}

theorem dyadic_offset (H : ℝ) (j : ℕ) (hy : y ∈ Icc (-1:ℝ) 2) :
    |dyadic H j y - H/2 - y| ≤ 174 := by
  obtain ⟨hl,hu⟩ := dyadic_meeting H y j
  have h₁ : 0 < (5/2)/(2:ℝ)^j := by positivity
  have h₂ : (7/2)/(2:ℝ)^j ≤ 7/2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hy.1,hy.2,h₁,h₂]

theorem dyadic_crossing_window (hH : 512 ≤ H) (hy : y ∈ Icc (-1:ℝ) 2)
    (h₀ : Y 0 = dyadic H j y)
    (he : ∀ t ∈ Icc 0 H, |Y t - Y 0 + t| ≤ 1) :
    y ∈ Icc (Y H) (Y 0) ∧ Y H ≤ y-1 ∧
    ∀ t ∈ Icc 0 H, Y t = y → |t-H/2| ≤ 175 := by
  have hpos : 0 ≤ H := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp (dyadic_offset H j hy)
  have hlast := (abs_le.mp (he H (right_mem_Icc.mpr hpos))).2
  refine ⟨⟨by linarith,by linarith⟩,by linarith,?_⟩
  intro t ht ht'
  obtain ⟨hl',hu'⟩ := abs_le.mp (he t ht)
  rw [abs_le]
  constructor <;> linarith

theorem dyadic_hit (hH : 512 ≤ H) (hy : y ∈ Icc (-1:ℝ) 2)
    (h₀ : Y 0 = dyadic H j y) (hc : ContinuousOn Y (Icc 0 H))
    (hd : StrictAntiOn Y (Icc 0 H)) (he : ∀ t ∈ Icc 0 H, |Y t - Y 0 + t| ≤ 1) :
    (∃! t ∈ Icc 0 H, Y t = y) ∧ Y H ≤ y-1 ∧
    ∀ t ∈ Icc 0 H, Y t = y → |t-H/2| ≤ 200 := by
  obtain ⟨hb,hx,ht⟩ := dyadic_crossing_window hH hy h₀ he
  obtain ⟨τ,hτ,hτ'⟩ := intermediate_value_Icc' (by linarith : 0 ≤ H) hc hb
  exact ⟨⟨τ,⟨hτ,hτ'⟩,fun _ hs => hd.injOn hs.1 hτ (hs.2.trans hτ'.symm)⟩,
    hx,fun t h e => (ht t h e).trans (by norm_num)⟩

/-- The time and the first component of (8.8) vary continuously with
the trajectory parameter. The target location is fixed by the mesh. -/
theorem dyadic_hit_update {Ω : Type*} [TopologicalSpace Ω] {X D : Ω → ℝ → ℝ}
    (hH : 512 ≤ H) (hy : y ∈ Icc (-1:ℝ) 2)
    (hx : ContinuousOn (Function.uncurry X) (univ ×ˢ Icc 0 H))
    (hc : ContinuousOn (Function.uncurry D) (univ ×ˢ Icc 0 H))
    (h₀ : ∀ z, D z 0 = dyadic H j y) (hd : ∀ z, StrictAntiOn (D z) (Icc 0 H))
    (he : ∀ z, ∀ t ∈ Icc 0 H, |D z t - D z 0 + t| ≤ 1) :
    ∃ τ : Ω → ℝ, Continuous τ ∧ Continuous (fun z => hitUpdate (X z) (τ z) y) ∧
      ∀ z, τ z ∈ Icc 0 H ∧ D z (τ z) = y ∧
        (∀ t ∈ Icc 0 H, D z t = y → t = τ z) ∧ |τ z-H/2| ≤ 200 ∧
        (hitUpdate (X z) (τ z) y = X z 0 ↔ X z (τ z) = y) := by
  have hpos : 0 ≤ H := by linarith
  have h := fun z => dyadic_crossing_window hH hy (h₀ z) (he z)
  obtain ⟨τ,hτ,hh⟩ := cell_hit (a := fun _ => y) hpos hc hd continuous_const (fun z => (h z).1)
  refine ⟨τ,hτ,?_,?_⟩
  · apply continuousOn_univ.mp
    exact hitUpdate_continuousOn (X := X) (τ := τ) (c := fun _ => y)
      hpos hx hτ.continuousOn continuousOn_const (fun z _ => (hh z).1)
  · intro z
    obtain ⟨ht,ht',hu,_⟩ := hh z
    exact ⟨ht,ht',hu,((h z).2.2 _ ht ht').trans (by norm_num),hitUpdate_fixed⟩

/-- A speed error at most 1/H gives a position error at most one on
the whole slab, and strictly negative secants. -/
theorem principal_d_drift (hH : 512 ≤ H) (hl : LipschitzOnWith K Y (Icc 0 H))
    (hv : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∃ v : ℝ, |v+1| ≤ 1/H ∧ HasDerivAt Y v t) :
    StrictAntiOn Y (Icc 0 H) ∧ ∀ t ∈ Icc 0 H, |Y t - Y 0 + t| ≤ 1 := by
  have hpos : 0 < H := by linarith
  have hsmall : 1/H < 1/2 := (div_lt_iff₀ hpos).mpr (by linarith)
  have ha : AcousticBand H 1 Y := by
    filter_upwards [hv] with t ht
    obtain ⟨v,hv,hd⟩ := ht
    exact ⟨v,hv.trans_lt hsmall,hd⟩
  refine ⟨fun s hs t ht hst => ?_,?_⟩
  · linarith [(acoustic_secants hl ha hs ht hst.le).2]
  intro t ht
  have h₀ : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr hpos.le
  have hz : LipschitzOnWith 0 (fun _ : ℝ => (0:ℝ)) (Icc 0 H) :=
    (LipschitzWith.const _).lipschitzOnWith
  have hlo : (-1-1/H)*(t-0) ≤ (Y t-0)-(Y 0-0) := by
    refine secant_of_ae_speed hl hz ?_ 0 h₀ t ht ht.1
    filter_upwards [hv] with s hs
    obtain ⟨v,hv,hd⟩ := hs
    exact ⟨_,_,hd,hasDerivAt_const s 0,by linarith [(abs_le.mp hv).1]⟩
  have hhi : (1-1/H)*(t-0) ≤ (0-Y t)-(0-Y 0) := by
    refine secant_of_ae_speed hz hl ?_ 0 h₀ t ht ht.1
    filter_upwards [hv] with s hs
    obtain ⟨v,hv,hd⟩ := hs
    exact ⟨_,_,hasDerivAt_const s 0,hd,by linarith [(abs_le.mp hv).2]⟩
  have htime : 1/H*t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2
    (by positivity : 0 ≤ 1/H)).trans_eq (div_mul_cancel₀ _ hpos.ne')
  rw [abs_le]
  constructor <;> linarith only [hlo,hhi,htime]

variable {γ J : ℝ} {p : State}

/-- The strict band of §8.1 is not sufficient for an O(1) meeting
window by itself. Use the uniform state estimate and let the mass
threshold depend on the desired speed tolerance. -/
theorem trial_velocity_d_error (hg : 1 < γ) (hp : Physical γ p)
    (hn : acousticC γ (log (pressure γ p)) (entropy γ p) = 1)
    (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Icc (0:ℝ) δ,
      ∀ {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ}
        {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}, TrialSystem γ H V J p U A q c R →
      ∀ t ∈ Icc 0 H, ∀ x : ℝ, ∀ I : Finset ι, ∀ S : Set ℝ,
        |trialVelocity γ (-1) (U t x) (q t) (R t) I S + 1| < ε := by
  have hphys : {u | Physical γ u} ∈ 𝓝 p := (physical_open hg).mem_nhds hp
  have hq := ((pressure_smooth γ).continuousOn.continuousAt hphys).log hp.2.ne'
  have hs := (entropy_smooth hg).continuousOn.continuousAt hphys
  let c := fun u => acousticC γ (log (pressure γ u)) (entropy γ u)
  have hc : ContinuousAt c p := by
    unfold c acousticC cOut
    exact continuousAt_const.mul
      ((continuousAt_const.mul (continuousAt_const.add hq)).sub (hs.div_const _)).rexp
  have hχ : Continuous (chi γ) := by unfold chi; fun_prop
  let F := fun z : State × ℝ => |-c z.1 * chi γ (-z.2) + 1|
  have hfst : ContinuousAt (fun z : State × ℝ => c z.1) (p,0) :=
    hc.comp (f := Prod.fst) (x := (p,(0:ℝ))) continuousAt_fst
  have hF : ContinuousAt F (p,0) :=
    ((hfst.neg.mul (hχ.comp continuous_snd.neg).continuousAt).add continuousAt_const).abs
  have he : F (p,0) < ε := by simpa [F,c,hn] using hε
  obtain ⟨r,hr,hm⟩ := nhds_basis_closedBall.mem_iff.mp (hF.eventually (gt_mem_nhds he))
  obtain ⟨d,C,hd,hC,hb⟩ := trialBound (J := J) hg hp hH
  refine ⟨min d (min (r/C) (r/2)),by positivity,?_⟩
  intro V hv ι _ U A q v R sys t ht x I S
  obtain ⟨hd',hm'⟩ := le_min_iff.mp hv.2
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hm'
  obtain ⟨a,ha,hx,_⟩ := (hb V ⟨hv.1,hd'⟩ sys t ht).2.1
  have hi := sys.submass ht I
  rw [trialVelocity_d]
  apply hm (a := (U t x,∑ i ∈ I, ∫ z, q t i z))
  rw [mem_closedBall,Prod.dist_eq,dist_eq_norm,Real.dist_eq,sub_zero,abs_of_nonneg hi.1]
  apply max_le
  · exact (hx x).trans (ha.2.trans (by rw [mul_comm]; exact (le_div_iff₀ hC).mp h₁))
  · exact hi.2.trans (by linarith only [h₂])

/-- Application to every principal d center following the actual
velocity law, uniformly in the finite label set and generation. -/
theorem trial_dyadic_hit (hg : 1 < γ) (hp : Physical γ p)
    (hn : acousticC γ (log (pressure γ p)) (entropy γ p) = 1)
    (hH : 512 ≤ H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Icc (0:ℝ) δ,
      ∀ {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ}
        {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}, TrialSystem γ H V J p U A q c R →
      ∀ {Y : ℝ → ℝ} {K : ℝ≥0}, LipschitzOnWith K Y (Icc 0 H) →
      (∀ᵐ t ∂volume.restrict (Icc 0 H), ∃ x I S,
        HasDerivAt Y (trialVelocity γ (-1) (U t x) (q t) (R t) I S) t) →
      StrictAntiOn Y (Icc 0 H) ∧ (∀ t ∈ Icc 0 H, |Y t - Y 0 + t| ≤ 1) ∧
      ∀ (j : ℕ) (y : ℝ), y ∈ Icc (-1:ℝ) 2 → Y 0 = dyadic H j y →
        (∃! t ∈ Icc 0 H, Y t = y) ∧ Y H ≤ y-1 ∧
        ∀ t ∈ Icc 0 H, Y t = y → |t-H/2| ≤ 200 := by
  have hpos : 0 < H := by linarith
  obtain ⟨δ,hδ,hb⟩ := trial_velocity_d_error (J := J) hg hp hn hpos.le
    (show 0 < 1/H by positivity)
  refine ⟨δ,hδ,?_⟩
  intro V hv ι _ U A q c R sys Y K hl hd
  have hs : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∃ v : ℝ, |v+1| ≤ 1/H ∧ HasDerivAt Y v t := by
    filter_upwards [hd,ae_restrict_mem measurableSet_Icc] with t hder ht
    obtain ⟨x,I,S,he⟩ := hder
    exact ⟨_,(hb V hv sys t ht x I S).le,he⟩
  obtain ⟨hanti,herr⟩ := principal_d_drift hH hl hs
  exact ⟨hanti,herr,fun _ _ hy h₀ => dyadic_hit hH hy h₀ hl.continuousOn hanti herr⟩

end Glass
