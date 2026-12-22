import Paper.Sections.LaunchSilence
import Paper.Sections.LeafSchedule

/-! §8.1. Turn the timed routing formula into the launch assumptions.
Attaching the hitting times leaves the launch table, bands and rates unchanged. -/
noncomputable section
open Set Real MeasureTheory
open scoped Classical
namespace Glass.LeafTable

variable {H γ c b C K V : ℝ} {N n : ℕ} {κ : Type} [Fintype κ] {H₀ : ℝ → ℝ}
    {F : Run H N n κ} {x : Domain H c b N n} {e : DyadicLabel N n ↪ κ}
    {T : LaunchTable H N (DyadicLabel.principals e)}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

omit [Fintype κ] in
theorem LaunchRule.timedRows (hr : LaunchRule H₀ F T hw) : T.TimedRows H₀ hw F := by
  obtain ⟨r,_,h⟩ := hr
  filter_upwards [h] with t ht
  filter_upwards [ht] with z hz
  obtain ⟨j,hj,_,_,he⟩ := hz
  exact ⟨j,_,_,hj,he⟩

theorem LaunchRule.motion (hr : LaunchRule H₀ F T hw) (hs : Starts e F x)
    (hstrength : TotalStrength F.a F.d F.k F.P C K V)
    (hvel : ∀ i ∉ DyadicLabel.principals e, ∀ᵐ t ∂volume.restrict (Icc (T.time i) H),
      F.v t (ld i) = -acousticC γ (log (pressure γ (F.U t (F.d.X i t))))
        (entropy γ (F.U t (F.d.X i t)))) :
    LaunchMotion γ F (DyadicLabel.principals e) T.time :=
  ⟨fun _ hi => Ico_subset_Icc_self (T.time_mem hw.1 hi),
    T.silent hw hstrength hs.ordinary hr.timedRows,hvel⟩

theorem LaunchRule.rows_of_valid (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ≤ (1:ℝ),
    ∀ {κ : Type} [Fintype κ] {N n : ℕ} {H₀ : ℝ → ℝ}
      {F : Run H N n κ} {x : Domain H c b N n} {e : DyadicLabel N n ↪ κ}
      {T : LaunchTable H N (DyadicLabel.principals e)}
      {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {τ : Fin (count H N n) → ℝ},
      (attach F τ).Valid γ (reference γ) c b → LaunchRule H₀ F T hw → Starts e F x →
      (∀ i ∉ DyadicLabel.principals e, ∀ᵐ t ∂volume.restrict (Icc (T.time i) H),
        F.v t (ld i) = -acousticC γ (log (pressure γ (F.U t (F.d.X i t))))
          (entropy γ (F.U t (F.d.X i t)))) →
      LaunchRows γ (attach F τ) H₀ (DyadicLabel.principals e) := by
  obtain ⟨ε,hε,hzero⟩ := LaunchTable.silent_valid hg hH
  refine ⟨ε,hε,?_⟩
  intro b hb c hc κ _ N n H₀ F x e T hw τ hv hr hs hvel
  have htimed : T.TimedRows H₀ hw (attach F τ) := hr.timedRows
  have hz := hzero b hb c hc (F:=attach F τ) (T:=T) (hw:=hw) (H₀:=H₀)
    hv hs.ordinary htimed
  have hm : LaunchMotion γ (attach F τ) (DyadicLabel.principals e) T.time :=
    ⟨fun _ hi => Ico_subset_Icc_self (T.time_mem hw.1 hi),
      fun i hi t ht he => hz i hi t ht he.le,hvel⟩
  obtain ⟨r,hX,h⟩ := hr
  apply T.rows (F:=attach F τ) hw hX r hm hs.ordinary
  filter_upwards [h] with t ht
  filter_upwards [ht] with z hz'
  obtain ⟨j,_,_,_,he⟩ := hz'
  exact ⟨j,_,he⟩

end Glass.LeafTable
