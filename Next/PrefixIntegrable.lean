import Next.ArrayBounds

/-! §8.4. Spatial integrability of the actual rates on a prefix.
The state at the latest launch and the current state both lie in the prefix. -/

open Set MeasureTheory
open scoped Classical
namespace Glass.LeafTable
set_option backward.isDefEq.respectTransparency false

variable {H γ c b M B r δ C L : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

theorem ArrayBounds.prefix_integrable
    (ha : ArrayBounds γ H₀ hw (actualPairs γ H₀ φ c b σ) M B r L)
    (hr : SliceRange γ (reference γ) r δ C) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (hB : B ≤ δ) (hH : 0 < H) (hN : 0 < N) (p : Branch c b σ)
    {u : ℝ → EState H N n} {t : ℝ} (ht : t ∈ Icc 0 H)
    (hm : ∀ s ∈ Icc 0 t, u s ∈ massRegion γ M B r H N n) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i, Integrable (fun x =>
      (orbitBook hH H₀ hw (actualBook γ H₀ φ c b σ hN) (fun _ => u) p s x).rate i) := by
  obtain ⟨D,_,hb⟩ := pairBook_bound H N n
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs' : s ∈ Ico 0 H := ⟨hs.1.le,hs.2.trans_le ht.2⟩
  obtain ⟨j,hj⟩ := launchTime_step hw.1 hs'
  have he : s ∈ Ico (launchTime j) (launchEnd j) := by
    rw [(launchEnd_spec hw.1 j).1]
    exact ⟨hj.1,lt_min hs'.2 hj.2⟩
  have hv := hm s (Ioo_subset_Icc_self hs)
  have hu := hm (launchTime j) ⟨(launchTime_mem hw.1 j).1,hj.1.trans hs.2.le⟩
  let P := pattern H₀ (meshWidth 0 N) (leftStart σ p) s
  let y := atLaunch H₀ hw j (u (launchTime j))
  let f := actualPairs γ H₀ φ c b σ
  have hq : ((p,s),y) ∈ validInputs γ H₀ hw M B r c b σ j P :=
    ⟨subset_closure ⟨⟨he.1,he.2.le⟩,rfl⟩,_,hu,rfl⟩
  intro i
  simp only [orbitBook,batchOf_eq hH hw.1 he]
  refine rate_integrable_of_bound (N := N) (K := D * L)
    (actual_rate_meas (hN := hN) hr hc hφ hw.1 hB j P p y s (u s) hv i) ?_
    (fun _ hz => off_cellUnion hN f j P p y s (u s) hz i)
  exact fun z => hb hN f j P p y s (u s) z (atLaunch_abs hc hf j (u (launchTime j)))
    L ha.nonneg (fun d => ha.bound j P _ hq _ hv d z) i

end Glass.LeafTable
