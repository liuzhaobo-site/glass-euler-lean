import Paper.Sections.SortedRaw
import Paper.Sections.LaunchSilenceRows

/-! §§8.1 and 8.5. Read the payer at its original address. All velocities,
masses, supports and charges are evaluated in the sorted trial itself. -/
noncomputable section
open Set Real MeasureTheory
open scoped Classical
namespace Glass.LeafTable
variable {H γ c b : ℝ} {N n : ℕ} {κ : Type} {H₀ φ : ℝ → ℝ}
    {σ : Order H N n} {F : Run H N n κ} {x : Branch c b σ}
    {e : DyadicLabel N n ↪ κ} {T : LaunchTable H N (DyadicLabel.principals e)}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}
    {τ : Fin (count H N n) → ℝ} {W : Fin (n+1) → Fin (10*N) → ℝ}

def originalPayers (σ : Order H N n) (F : Run H N n κ) : Run H N n κ :=
  { F with P := fun t x => { F.P t x with payer := σ ∘ (F.P t x).payer } }

variable [Fintype κ]

theorem sorted_assigned (hr : LaunchRule H₀ (originalPayers σ F) T hw)
    (ht : Timed e F.d.X τ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ z, AssignedAt F.d (F.P t z) (meshCenter N)
      (preSlots (slots H N n) σ) (meshWidth 0 N) t z (τ ∘ σ) (site H N n ∘ σ) := by
  filter_upwards [hr.assigned ht] with t h
  filter_upwards [h] with z hz
  refine ⟨hz.inside,hz.cell,hz.launch,?_⟩
  intro hn i
  exact ⟨(preSlots_mem _ _ _).mpr (hz.payer hn i).1,(hz.payer hn i).2⟩


theorem sorted_launch (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ≤ (1:ℝ),
    ∀ {κ : Type} [Fintype κ] {N n : ℕ} {σ : Order H N n} {F : Run H N n κ}
      {x : Branch c b σ} {e : DyadicLabel N n ↪ κ}
      {T : LaunchTable H N (DyadicLabel.principals e)}
      {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}
      {τ : Fin (count H N n) → ℝ} {W : Fin (n+1) → Fin (10*N) → ℝ},
    Raw γ e σ F x → (complete σ F τ W).Valid γ (reference γ) c b →
    LaunchRule H₀ (originalPayers σ F) T hw →
    (∀ i ∉ DyadicLabel.principals e, ∀ᵐ t ∂volume.restrict (Icc (T.time i) H),
      F.v t (ld i) = -acousticC γ (log (pressure γ (F.U t (F.d.X i t))))
        (entropy γ (F.U t (F.d.X i t)))) →
    LaunchRows γ (complete σ F τ W) H₀ (DyadicLabel.principals e) := by
  obtain ⟨ε,hε,hzero⟩ := LaunchTable.silent_valid hg hH
  refine ⟨ε,hε,?_⟩
  intro b hb c hc κ _ N n σ F x e T hw τ W hs hv hr hvel
  have hrows : T.TimedRows H₀ hw (complete σ F τ W) := hr.timedRows
  have hz := hzero b hb c hc hv hs.ordinary hrows
  have hm : LaunchMotion γ (complete σ F τ W) (DyadicLabel.principals e) T.time :=
    ⟨fun _ hi => Ico_subset_Icc_self (T.time_mem hw.1 hi),
      fun i hi t ht he => hz i hi t ht he.le,hvel⟩
  obtain ⟨r,hX,h⟩ := hr
  apply T.rows (F := complete σ F τ W) hw hX r hm hs.ordinary
  filter_upwards [h] with t ht
  filter_upwards [ht] with z hz'
  obtain ⟨j,_,_,_,he⟩ := hz'
  exact ⟨j,_,he⟩

theorem sorted_schedule (hN : 2^n ≤ N) (hφ : IsLeafKernel φ)
    (hs : Raw γ e σ F x) (hr : LaunchRule H₀ (originalPayers σ F) T hw)
    (ht : Timed e F.d.X τ) (hb : W 0 = x.val.1.val)
    (hl : ∀ l, F.a.φ l = leafShape φ (meshWidth 0 N ^ 5))
    (hd : ∀ i, AcousticBand H 1 (F.d.X i) ∧ F.d.φ i = leafShape φ (meshWidth 0 N ^ 5))
    (hk : ∀ r, F.k.φ r = leafShape φ (2*meshWidth 0 N) ∧
      ∀ s ∈ Icc 0 H, F.k.X r s = meshCenter N r) :
    MeshSchedule (preSlots (slots H N n) σ) (sortedTag σ) x.val.1 (complete σ F τ W)
      (Equiv.refl _) (DyadicLabel.indices e) (meshCenter N) (DyadicLabel.principals e)ᶜ
      (DyadicLabel.principals e) φ := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  refine ⟨hb,?_,fun _ => rfl,?_,DyadicLabel.assigned_mass e (F := F) hs.dmass,?_,
    DyadicLabel.table e (F := complete σ F τ W) hN hs.right,
    DyadicLabel.covered e,DyadicLabel.unique e⟩
  · refine ⟨hφ,hw,fun l => ⟨hs.vel l,hl l⟩,hd,fun r => ⟨hs.stationary r,hk r⟩,
      fun i hi => hs.ordinary i (Finset.mem_compl.mp hi),?_,?_,sorted_assigned hr ht⟩
    · intro l h
      rw [preSlots_mem] at h
      obtain ⟨j,u,he⟩ := (covers H N n _).mp h
      refine ⟨ht.time _,site_mem hn hw.2 _,?_⟩
      change |τ (σ l)-H/2| ≤ 200
      rw [← he]
      exact ht.window j u
    · intro i hi
      obtain ⟨j,u,rfl⟩ := DyadicLabel.covered e i (by simpa using hi)
      refine ⟨τ (tag H N n j u),ht.time _,?_,ht.window j u⟩
      change F.d.X _ _ ∈ _
      rw [ht.meet]
      exact center_mem hn u
  · intro j u
    simpa only [complete,Function.comp_apply,sortedTag,Equiv.apply_symm_apply] using
      (site_tag (H:=H) (n:=n) j u)
  · intro j u
    simpa only [complete,Function.comp_apply,sortedTag,Equiv.apply_symm_apply] using ht.meet j u

end Glass.LeafTable

