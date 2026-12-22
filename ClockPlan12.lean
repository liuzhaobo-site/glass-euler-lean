import ClockRow12

/-! Shift only the geometric clocks. The two weighted histories keep
their original labels, including all future births. -/
noncomputable section
open Set Real MeasureTheory
namespace Glass.MixedGrid12
open New12 Initial12 Evolution12 Evolution12.Run
variable {G H : FrontHistory}
  {ι η : Type} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  {γ X δ C δ' C' κ T M A A' B B' u v : ℝ} {K : Set Point} {m m' k l : ℕ}
  {U V : Path}
  {a : Run G ι γ X δ C 2 K m} {b : Run H η γ X δ' C' 2 K m'}
  {q c₀ : Connector}
  (hu : G.Evolves γ δ A B 2 K (reference γ) U)
  (hv : H.Evolves γ δ' A' B' 2 K (reference γ) V)

private theorem seenX_le (a b : SlabData) (t : ℝ) (i : Fin a.m) : seenX a b t i ≤ b.m := by
  unfold seenX
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem seenY_le (a b : SlabData) (t : ℝ) (j : Fin b.m) : seenY a b t j ≤ a.m := by
  unfold seenY
  exact (Finset.card_filter_le _ _).trans (by simp)

include hu hv in
theorem OneFront.clock_rate (hq : ZeroConnector q) (h : OneFront a b q c₀ κ T)
    (hA : A ≤ 1) (hA' : A' ≤ 1) (hT : 0 ≤ T) (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v)
    (hk : k ≤ G.N) (hl : l ≤ H.N) {t : ℝ}
    (ht : t ∈ Ico ((clock G u).t k) ((clock G u).t (k+1)) ∩
      Ico ((clock H v).t l) ((clock H v).t (l+1))) :
    localRate ((clock G u).b k) ((clock H v).b l) (density a b q κ k l) t ≤
      T*((δ+B)+(δ'+B')) := by
  obtain ⟨_,_,hu₁,hu₂,_⟩ := hu.2.2.2.2 k hk
  obtain ⟨_,_,hv₁,hv₂,_⟩ := hv.2.2.2.2 l hl
  have ha := (clock_faces hu hu₀).row k hk
  have hb := (clock_faces hv hv₀).row l hl
  have hr := lt_min ht.1.2 ht.2.2
  rw [local_balance hr (ha _ ⟨ht.1.1,ht.1.2.le⟩).1 (ha _ ⟨ht.1.1.trans hr.le,min_le_left _ _⟩).1
    (hb _ ⟨ht.2.1,ht.2.2.le⟩).1 (hb _ ⟨ht.2.1.trans hr.le,min_le_right _ _⟩).1
    _ _ (flux_corner a b (c₀ := c₀) hq hk hl κ),mul_add]
  simp only [residual_eq]
  apply add_le_add
  · apply sum_front _ hu.1 hT (hu₁.trans hA) hu₂
    intro j
    apply h.left k hk l hl
    exact seenX_le ((clock G u).b k) ((clock H v).b l) t j
  apply sum_front _ hv.1 hT (hv₁.trans hA') hv₂
  intro j
  apply h.right k hk l hl
  exact seenY_le ((clock G u).b k) ((clock H v).b l) t j

include hu hv in
theorem OneFront.later (hg : 1 < γ) (hq : ZeroConnector q)
    (h : OneFront a b q c₀ κ T) (he : EquivRows a b q M)
    (hA : A ≤ 1) (hA' : A' ≤ 1) (hT : 0 ≤ T) (hκ : 0 ≤ κ)
    (hc : κ*(a.total+b.total) ≤ 1)
    (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v) (t : ℝ) (ht : 0 ≤ t)
    (hu₁ : u+t ≤ 8) (hv₁ : v+t ≤ 8) :
    whole (U (u+t)) (V (v+t)) ≤ 2*M*whole (U u) (V v) + T*((δ+B)+(δ'+B'))*t := by
  have hf := clock_faces hu hu₀
  have hf' := clock_faces hv hv₀
  let p : Plan γ (2*M) (T*((δ+B)+(δ'+B'))) (clock G u) (clock H v) := {
    weight := density a b q κ
    bound := (h.plan hu hv hg hq he hA hA' hT hκ hc).bound
    stepX := fun i hi j hj ht => clock_event_X a b hg hq hκ hi hj ((hf'.row j hj _ ht).1)
    stepY := fun i hi j hj ht => clock_event_Y a b hg hq hκ hi hj ((hf.row i hi _ ht).1)
    rate_le := fun _ hi _ hj _ ht => h.clock_rate hu hv hq hA hA' hT hu₀ hv₀ hi hj ht }
  obtain ⟨i,hi,h₁⟩ := hu.cover (u+t) ⟨add_nonneg hu₀ ht,hu₁⟩
  obtain ⟨j,hj,h₂⟩ := hv.cover (v+t) ⟨add_nonneg hv₀ ht,hv₁⟩
  simpa only [add_zero] using p.late hf hf' i hi j hj t
    ⟨(clock_span _ _ _ _).mpr h₁,(clock_span _ _ _ _).mpr h₂⟩ ht

end Glass.MixedGrid12
