import Paper.Sections.AllocationTrial
import Paper.Sections.AcousticMotion

/-! First component of (8.8). The existing scalar hitUpdate is applied
simultaneously on a chosen set of labels. Parameters may move the target
time as well as its position. -/
noncomputable section
open Set MeasureTheory Real
namespace Glass
variable {ι : Type} {H t y ω : ℝ}

/-- The trial band already supplies the lower speed bound. We retain
the sharper upper endpoint 3/2, allowing equality at that endpoint.
No bound on the old initial coordinate is needed. -/
theorem TrialBand.hitUpdate_mem (a : TrialBand ι .a H) (l : ι)
    (hv : ∀ᵐ s ∂volume.restrict (Icc 0 H), deriv (a.X l) s ≤ 3/2)
    (hH : 2 ≤ H) (ht : t ∈ Icc 0 H) (hy : y ∈ Icc (-1:ℝ) 2) :
    hitUpdate (a.X l) t y ∈ Icc (-2*H) (2*H) := by
  have h₀ : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hz : LipschitzOnWith 0 (fun _ : ℝ => (0:ℝ)) (Icc 0 H) :=
    (LipschitzWith.const _).lipschitzOnWith
  have hlo : (1:ℝ)/2*(t-0) ≤ (a.X l t-0) - (a.X l 0-0) := by
    refine secant_of_ae_speed (a.lip l) hz ?_ 0 h₀ t ht ht.1
    filter_upwards [a.speed l] with s hs
    obtain ⟨v,hv,hd⟩ := hs
    exact ⟨v,0,hd,hasDerivAt_const s 0,by simpa using hv.1⟩
  have hhi : (-3:ℝ)/2*(t-0) ≤ (0-a.X l t) - (0-a.X l 0) := by
    refine secant_of_ae_speed hz (a.lip l) ?_ 0 h₀ t ht ht.1
    filter_upwards [a.speed l,hv] with s hs hder
    obtain ⟨v,_,hd⟩ := hs
    rw [hd.deriv] at hder
    exact ⟨0,v,hasDerivAt_const s 0,hd,by linarith⟩
  unfold hitUpdate
  constructor <;> linarith [ht.1,ht.2,hy.1,hy.2]

variable {Ω : Type*} [TopologicalSpace Ω] {D : Set Ω}

theorem hitUpdate_continuousOn {X : Ω → ℝ → ℝ} {τ c : Ω → ℝ}
    (hH : 0 ≤ H)
    (hx : ContinuousOn (fun z : Ω × ℝ => X z.1 z.2) (D ×ˢ Icc 0 H))
    (ht : ContinuousOn τ D) (hy : ContinuousOn c D) (hm : MapsTo τ D (Icc 0 H)) :
    ContinuousOn (fun u => hitUpdate (X u) (τ u) (c u)) D := by
  have h₀ : ContinuousOn (fun u => X u 0) D :=
    hx.comp (f := fun u => (u,0)) (continuousOn_id.prodMk continuousOn_const)
      (fun _ hu => ⟨hu,left_mem_Icc.mpr hH⟩)
  have he : ContinuousOn (fun u => X u (τ u)) D :=
    hx.comp (f := fun u => (u,τ u)) (continuousOn_id.prodMk ht) (fun _ hu => ⟨hu,hm hu⟩)
  exact (h₀.add hy).sub he

def hitBatch (s : Finset ι) (X : ι → ℝ → ℝ) (τ c : ι → ℝ) : s → ℝ :=
  fun l => hitUpdate (X l) (τ l) (c l)

theorem hitBatch_fixed {s : Finset ι} {X : ι → ℝ → ℝ} {τ c : ι → ℝ} :
    hitBatch s X τ c = (fun l : s => X l 0) ↔ ∀ l ∈ s, X l (τ l) = c l := by
  constructor
  · intro he l hl
    exact hitUpdate_fixed.mp (congrFun he ⟨l,hl⟩)
  · intro he
    exact funext fun l : s => hitUpdate_fixed.mpr (he l l.property)

theorem hitBatch_continuousOn (s : Finset ι) {X : Ω → ι → ℝ → ℝ} {τ c : Ω → ι → ℝ}
    (hH : 0 ≤ H)
    (hx : ∀ l ∈ s, ContinuousOn (fun z : Ω × ℝ => X z.1 l z.2) (D ×ˢ Icc 0 H))
    (ht : ∀ l ∈ s, ContinuousOn (fun u => τ u l) D)
    (hy : ∀ l ∈ s, ContinuousOn (fun u => c u l) D)
    (hm : ∀ l ∈ s, MapsTo (fun u => τ u l) D (Icc 0 H)) :
    ContinuousOn (fun u => hitBatch s (X u) (τ u) (c u)) D := by
  apply continuousOn_pi.mpr
  intro l
  exact hitUpdate_continuousOn (X := fun u => X u l) hH (hx l l.property)
    (ht l l.property) (hy l l.property) (hm l l.property)

theorem hitBatch_range (a : TrialBand ι .a H) (s : Finset ι) {τ c : ι → ℝ}
    (hH : 2 ≤ H)
    (hv : ∀ l ∈ s, ∀ᵐ u ∂volume.restrict (Icc 0 H), deriv (a.X l) u ≤ 3/2)
    (ht : ∀ l ∈ s, τ l ∈ Icc 0 H) (hc : ∀ l ∈ s, c l ∈ Icc (-1:ℝ) 2) :
    hitBatch s a.X τ c ∈ Icc (fun _ => -2*H) (fun _ => 2*H) := by
  have h (l : s) := a.hitUpdate_mem l (hv l l.property) hH (ht l l.property) (hc l l.property)
  exact ⟨fun l => (h l).1,fun l => (h l).2⟩

theorem hitBatch_range_acoustic (a : TrialBand ι .a H) (s : Finset ι) {τ c : ι → ℝ}
    (hH : 2 ≤ H) (hv : ∀ l ∈ s, AcousticBand H (-1) (a.X l))
    (ht : ∀ l ∈ s, τ l ∈ Icc 0 H) (hc : ∀ l ∈ s, c l ∈ Icc (-1:ℝ) 2) :
    hitBatch s a.X τ c ∈ Icc (fun _ => -2*H) (fun _ => 2*H) := by
  have h (l : s) := hitUpdate_range (a.lip l) (hv l l.property) hH
    (ht l l.property) (hc l l.property)
  exact ⟨fun l => (h l).1,fun l => (h l).2⟩

/-- For a compensator j = (r,t) the assigned point is (t,yᵣ - 2√ω). -/
theorem compensator_hitBatch (a : TrialBand ι .a H) (s : Finset ι) {τ c : ι → ℝ}
    (hH : 4 ≤ H) (hw : √ω ≤ 1/4)
    (hv : ∀ l ∈ s, ∀ᵐ u ∂volume.restrict (Icc 0 H), deriv (a.X l) u ≤ 3/2)
    (ht : ∀ l ∈ s, τ l ∈ Icc 0 H) (hc : ∀ l ∈ s, c l ∈ Icc (0:ℝ) 1) :
    let Y := hitBatch s a.X τ (fun l => c l - 2*√ω)
    Y ∈ Icc (fun _ => -2*H) (fun _ => 2*H) ∧
    (Y = (fun l : s => a.X l 0) ↔ ∀ l ∈ s, a.X l (τ l) = c l - 2*√ω) := by
  refine ⟨hitBatch_range a s (by linarith) hv ht ?_,hitBatch_fixed⟩
  intro l hl
  constructor <;> linarith [(hc l hl).1,(hc l hl).2,sqrt_nonneg ω]

end Glass
