import Paper.Sections.LeafAttach
import Paper.Sections.LaunchRoute

/-! §§8.1,8.5,9.1. Verify the prescribed mesh assignments from the
direct launch formula, base profiles, and clocks. -/
noncomputable section
open Set Real MeasureTheory
open scoped Classical
namespace Glass.LeafTable

variable {H γ c b : ℝ} {N n : ℕ} {κ : Type} [Fintype κ] {φ H₀ : ℝ → ℝ}
    {F : Run H N n κ} {x : Domain H c b N n} {e : DyadicLabel N n ↪ κ}
    {T : LaunchTable H N (DyadicLabel.principals e)}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}
    {τ : Fin (count H N n) → ℝ}

def LaunchRule (H₀ : ℝ → ℝ) (F : Run H N n κ)
    (T : LaunchTable H N (DyadicLabel.principals e))
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) : Prop :=
  ∃ r : Fin (Fintype.card (DyadicLabel.principals e)) ≃ ↥(DyadicLabel.principals e),
    (∀ i ∉ DyadicLabel.principals e, F.d.X i (T.time i) = T.center i) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
      ∃ j : LaunchBatch H N, t ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N) ∧
      (¬ Silent (F.P t x) → x ∈ meshCell 0 N (F.P t x).dest.val) ∧
      (∀ u, (F.P t x).payer u = comp H N n (u,j)) ∧
      (F.P t x).w = T.weights H₀ hw j (F.P t x).dest
        (fun k => F.d.X (r k) (launchTime j))

theorem LaunchRule.assigned (hr : LaunchRule H₀ F T hw) (ht : Timed e F.d.X τ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, AssignedAt F.d (F.P t x)
      (meshCenter N) (slots H N n) (meshWidth 0 N) t x τ (site H N n) := by
  obtain ⟨r,hX,hwts⟩ := hr
  filter_upwards [hwts] with t h
  filter_upwards [h] with x hx
  obtain ⟨j,hj,hcell,hpay,hwt⟩ := hx
  exact T.assignedAt (F := F) hw hX j _ hj rfl hcell hpay
    (fun u => ht.batch u j) (fun u => site_comp u j) hwt

theorem LaunchRule.rows (hr : LaunchRule H₀ F T hw) (hs : Starts e F x)
    (hm : LaunchMotion γ F (DyadicLabel.principals e) T.time) :
    LaunchRows γ F H₀ (DyadicLabel.principals e) := by
  obtain ⟨r,hX,hwts⟩ := hr
  apply T.rows hw hX r hm hs.ordinary
  filter_upwards [hwts] with t h
  filter_upwards [h] with x hx
  obtain ⟨j,-,-,-,hwt⟩ := hx
  exact ⟨j,_,hwt⟩

theorem schedule (hN : 2^n ≤ N) (hφ : IsLeafKernel φ)
    (hs : Starts e F x) (hr : LaunchRule H₀ F T hw) (ht : Timed e F.d.X τ)
    (hb : F.W 0 = x.1.val)
    (hl : ∀ l, AcousticBand H (-1) (F.a.X l) ∧ F.a.φ l = leafShape φ (meshWidth 0 N ^ 5))
    (hd : ∀ i, AcousticBand H 1 (F.d.X i) ∧ F.d.φ i = leafShape φ (meshWidth 0 N ^ 5))
    (hk : ∀ r, F.k.φ r = leafShape φ (2*meshWidth 0 N) ∧
      ∀ s ∈ Icc 0 H, F.k.X r s = meshCenter N r) :
    MeshSchedule (slots H N n) (tag H N n) x.1 (attach F τ) (Equiv.refl _)
      (DyadicLabel.indices e) (meshCenter N) (DyadicLabel.principals e)ᶜ
      (DyadicLabel.principals e) φ := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  refine ⟨hb,?_,fun u => rfl,fun j u => site_tag j u,
    DyadicLabel.assigned_mass e (F := F) hs.dmass,ht.meet,
    DyadicLabel.table e (F := attach F τ) hN hs.right,
    DyadicLabel.covered e,DyadicLabel.unique e⟩
  refine ⟨hφ,hw,hl,hd,fun r => ⟨hs.stationary r,hk r⟩,fun i hi =>
    hs.ordinary i (Finset.mem_compl.mp hi),?_,?_,hr.assigned ht⟩
  · intro l hl'
    obtain ⟨j,u,rfl⟩ := (covers H N n l).mp hl'
    exact ⟨ht.time _,site_mem hn hw.2 _,ht.window j u⟩
  · intro i hi
    obtain ⟨j,u,rfl⟩ := DyadicLabel.covered e i (by simpa using hi)
    refine ⟨τ (tag H N n j u),ht.time _,?_,ht.window j u⟩
    change F.d.X _ _ ∈ _
    rw [ht.meet]
    exact center_mem hn u

end Glass.LeafTable

