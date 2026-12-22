import Paper.Sections.MeshAmount

/-! §9.2. From the first instant at which the two prescribed kernels
are separated in the outgoing order, the stationary lower bound holds
on the full closed interval of radius one mesh width. -/
open Set MeasureTheory Real
namespace Glass

variable {γ H : ℝ} {p : State}

theorem CellCrossing.after {h A e u v r s w c τ t : ℝ} {φ X Y ma md B : ℝ → ℝ}
    (hc : CellCrossing γ h A e u v H r s w c τ φ X Y ma md B)
    (ht : t ∈ Icc 0 H) (hr : 0 < r+s) (hsep : r+s ≤ X t-Y t) :
    CellCrossing γ h A e u v t r s w c τ φ X Y ma md B := by
  have hτ : τ ≤ t := by
    by_contra! h
    linarith only [hc.xdir ht hc.time h.le,hc.ydir ht hc.time h.le,
      hc.xpos,hc.ypos,hsep,hr]
  have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have hseg : uIcc 0 t ⊆ uIcc 0 H := by
    rwa [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
  exact ⟨⟨hc.time.1,hτ⟩,hc.xpos,hc.ypos,hc.xdir.mono hsub,hc.ydir.mono hsub,
    hc.xac.mono hseg,hc.yac.mono hseg,
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hc.speed,
    hc.start,hsep,hc.radius,ae_restrict_of_ae_restrict_of_subset hsub hc.source⟩

section Passage
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {N n : ℕ}
    {c b G : ℝ} {J : Finset ι} {tag : CellTag ι N n}
    {W : Weights N c b} {F : MeshRun ι κ ν N n H} {z : Slot J (n+1) (Fin (10*N))}
    {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
    {y : ν → ℝ} {O : Finset κ} {φ : ℝ → ℝ} {w : ℕ → Fin (10*N) → ℝ}

theorem ShareBound.target_mass_lower (hs : ShareBound G c b F w)
    (ha : AllPass γ J tag W F r i y O φ) (hi : F.Seeded J z tag)
    (hz : F.update J c b = z) (hc : 0 < c) (hb : 0 < b) (j : Fin (n+1)) (u : Fin (10*N)) :
    w j.val u / (max 1 (4096*G) * generationMass c b j.val) ≤ F.a.m (tag j u) 0 := by
  rw [hi.realized hz j u,← hs.realized j]
  exact generation_target_lower (n := n+1) hc hb w (fun a h => hs.nonneg a h.le)
    (hs.initial ha) (fun a h => hs.total a (by omega)) j.val j.isLt u

/-- The actual translated shapes already contribute at least one third
on the assigned cell alone. No assumption on the masses is needed. -/
theorem AllPass.shape_overlap (ha : AllPass γ J tag W F r i y O φ)
    (hH : 512 ≤ H) (hi : F.Seeded J z tag) (hz : F.update J c b = z)
    (j : Fin (n+1)) (u : Fin (10*N)) {t : ℝ} (ht : t ∈ Icc 0 H)
    (hpass : 2*(meshWidth 0 N)^5 ≤ F.a.X (tag j u) t - F.d.X (i j u) t) :
    (1:ℝ)/3 ≤ ∫ s in (0:ℝ)..t, ∫ x in meshCell 0 N u.val,
      F.a.φ (tag j u) (x-F.a.X (tag j u) s) * F.d.φ (i j u) (x-F.d.X (i j u) s) := by
  let l := tag j u
  let d := i j u
  have hm := ha.mesh
  have hx := ((F.fixed z hi.initial hz).1 l).trans (ha.site j u)
  have hy := ha.hit j u
  obtain ⟨hτ,_,hτ'⟩ := hm.target l ((hi.covers l).mpr ⟨j,u,rfl⟩)
  obtain ⟨ha',hφ⟩ := hm.left l
  obtain ⟨hd',hψ⟩ := hm.right d
  have hw := hm.small
  have h0 := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hr := pow_pos hw.1 5
  have hsmall : (meshWidth 0 N)^5 ≤ meshWidth 0 N :=
    pow_le_of_le_one hw.1.le (by linarith only [hw.2]) (by decide)
  have hstart : F.a.X l 0 - F.d.X d 0 ≤ -((meshWidth 0 N)^5+(meshWidth 0 N)^5) := by
    have hy' : F.d.X d (F.τ l) = meshCenter N u := hy
    linarith only [(acoustic_secants (F.a.lip l) ha' h0 hτ hτ.1).1,
      (acoustic_secants (F.d.lip d) hd' h0 hτ hτ.1).2,hx,hy',
      (abs_le.mp hτ').1,hH,hsmall,hw.2]
  have hsub : uIcc 0 t ⊆ Icc 0 H := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hfinish : (meshWidth 0 N)^5+(meshWidth 0 N)^5 ≤ F.a.X l t - F.d.X d t := by
    rw [← two_mul]
    exact hpass
  have hspeed := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
    (acoustic_relative ha' hd')
  change (1:ℝ)/3 ≤ ∫ s in (0:ℝ)..t, ∫ x in meshCell 0 N u.val,
    F.a.φ l (x-F.a.X l s) * F.d.φ d (x-F.d.X d s)
  rw [hφ,hψ]
  refine (designated_crossing hm.kernel ht.1 hr hr
    ((F.a.lip l).mono hsub).absolutelyContinuousOnInterval
    ((F.d.lip d).mono hsub).absolutelyContinuousOnInterval hspeed hstart hfinish).2.trans_eq ?_
  apply intervalIntegral.integral_congr
  intro s hs
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hnot
  by_contra hn
  apply hnot
  apply (meshCenter_half N u).mpr
  exact (principal_overlap_cell hm.kernel hw.1 (by linarith only [hw.2])
    (F.a.lip l) (F.d.lip d) ha' hd' hτ hx hy (hsub hs) hn).1.le

end Passage

theorem mesh_output (hg : 1 < γ) (hp : p 1 = 0) (hH : 512 ≤ H) (G : ℝ) :
    ∃ ε D A : ℝ, 0 < ε ∧ 0 < D ∧ 0 < A ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {N n : ℕ}
      {J : Finset ι} {tag : CellTag ι N n} {F : MeshRun ι κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {φ : ℝ → ℝ} {w : ℕ → Fin (10*N) → ℝ},
      0 < N → F.Valid γ p c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → F.update J c b = z → ShareBound G c b F w →
      ∀ j : Fin (n+1), ∀ u, ∀ t ∈ Icc 0 H,
        2*(meshWidth 0 N)^5 ≤ F.a.X (tag j u) t - F.d.X (i j u) t →
        ∀ x, |x-meshCenter N u| ≤ meshWidth 0 N →
        D / √c * (w j.val u / meshWidth 0 N) ≤
          A * (b/4^j.val)^3 * F.a.m (tag j u) 0 / meshWidth 0 N ∧
        A * (b/4^j.val)^3 * F.a.m (tag j u) 0 / meshWidth 0 N ≤
          F.k.labelDensity t x (r u) := by
  let h := stateMatrix γ p 0 0
  have hh : 0 < h := exp_pos _
  obtain ⟨η,C,hη,hC,he⟩ := cell_estimate hg hp hH
  refine ⟨min 1 (η/11),shareCoeff γ h C 1 G,amountCoeff γ h C 1,by positivity,
    shareCoeff_pos hg hh hC 1 G,amountCoeff_pos hg hh hC 1,?_⟩
  intro b hb c hc ι κ ν _ _ _ N n J tag F W z r i y O φ w hN hv ha hi hz hs j u t ht hpass x hx
  have hm := ha.mesh
  have hb' := hb.1
  obtain ⟨hb₁,hbη⟩ := le_min_iff.mp hb.2
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc.2).2
  norm_num at h₀
  obtain ⟨hX,hcomp,_⟩ := F.fixed z hi.initial hz
  have hn := ((hm.plan hX).fixed hcomp).2
  let l := tag j u
  have hl : l ∉ J := (hi.covers l).mpr ⟨j,u,rfl⟩
  obtain ⟨hτ,_,hτ'⟩ := hm.target l hl
  obtain ⟨hcross,hbal⟩ := he (11*b) ⟨by positivity,by linarith⟩ hv.motion hv.rows hv.ba hv.bd hv.bk
    hv.eq h₀ (ha.active j u) (hn l hl) (hm.left l).1 (hm.right (i j u)).1 hm.small hτ hτ'
    ((hX l).trans (ha.site j u)) (ha.hit j u)
  have hu := hi.realized hz j u
  rw [← hs.realized j] at hu
  rw [ha.mass j u,hu] at hcross
  rw [TrialBand.labelDensity,(hm.stationary (r u)).2.1,(hm.stationary (r u)).2.2 t ht,
    ha.center u,hu]
  have hw := mesh_width_pos 0 hN
  exact generation_amount (n := n+1) hg hh hC hc.1 hb.1 w (fun a h => hs.nonneg a h.le)
    (hs.initial ha) (fun a h => hs.total a (by omega)) j.val j.isLt u hm.kernel
    (pow_pos hw 5) (pow_pos hw 5) hw hx
    (hcross.after ht (by positivity) (by rw [← two_mul]; exact hpass)) (hbal.passed ht)

end Glass
