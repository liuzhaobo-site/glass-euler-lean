import Next.ExactRows
import Next.RowRange

/-! §§7–8. The actual field reads its allocation equations without
assuming the existence of a chosen solution of any row. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {hN : 0 < N}
    {u : Branch c b σ → ℝ → EState H N n}

variable {r δ C K D M B : ℝ}

theorem Solves.actual_laws (h : Solves γ H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ (actualBook γ H₀ φ c b σ hN))) u)
    (hr : RowRange γ r δ C K D) (hH : 0 < H) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hres : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (hB : B ≤ δ)
    (hm : ∀ p t, t ∈ Icc 0 H → u p t ∈ massRegion γ M B r H N n)
    (hs : ∀ p, StrictVelocities H N n (actualRate hw.1
      (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ (actualBook γ H₀ φ c b σ hN)))) p (u p)))
    (p : Branch c b σ)
    (hmeas : MeasurableRows (orbitBook hH H₀ hw (actualBook γ H₀ φ c b σ hN) u p)) :
    let F := h.read hφ hs (orbitBook hH H₀ hw (actualBook γ H₀ φ c b σ hN) u)
      (fun z => extendedPath hH.le (gasPath γ H₀ φ (u z))) p
    CellLaws γ H₀ hw σ F (u p) := by
  intro F
  refine ⟨hmeas,(actualBook_routed γ H₀ φ c b σ hN hw).route_ae hH u p,
    mesh_rows_of_active hg hc hN hw hres
      (pair_plan hN hH H₀ hw (actualPairs γ H₀ φ c b σ) u p) ?_⟩
  obtain ⟨V,ε,hV,hε,he,hz⟩ := hr.tests
  have hh : 0 < stateMatrix γ (reference γ) 0 0 := Real.exp_pos _
  have ha := h.acoustic (hs p)
  have hv : F.v =ᵐ[volume.restrict (Icc 0 H)] spatialSpeed F.a F.d F.k :=
    bandSpeed_ae F.a F.d F.k
  filter_upwards [ae_restrict_mem measurableSet_Icc,h.exact_pairs hH hφ hs p,
    pair_speeds ha.left ha.right hv] with t ht hp hs'
  let w := meshWidth 0 N
  let Z := leftStart σ p
  let Y₀ := meshCenter N
  let S := principalSet H N n
  have ht' := hm p t ht
  have hb := le_trans ht'.2.1 hB
  have hu : F.U t = sliceProfile γ H₀ φ w Z Y₀ S t (u p t) := by
    have he' : F.U t = gasPath γ H₀ φ (u p) t :=
      extendedPath_eq hH.le (gasPath γ H₀ φ (u p)) ht
    rw [he',gasPath,h.initial]
    rfl
  have hZ : Continuous (fun x => stateMatrix γ (F.U t x)) := by
    rw [hu]
    have hu' := (hr.estimates hc hφ hw.1 Z Y₀ S t (u p t) δ hb le_rfl ht'.2.2).2.2.2
    exact continuous_iff_continuousAt.mpr fun x => (hu'.slice.1 x).continuousAt
  obtain ⟨hcol,hscale⟩ := hz (F.U t) hZ (by
    rw [hu]
    exact hr.matrix_near hc hφ hw.1 Z Y₀ S t (u p t) hb le_rfl ht'.2.2)
  have ht₁ : (∑ l, F.a.m l t) + (∑ i, F.d.m i t) + (∑ k, F.k.m k t) ≤ 2*V := by
    have heq := hb.trans hV
    rw [positiveTotal,Fintype.sum_sum_type,Fintype.sum_sum_type] at heq
    exact heq
  have hk : 0 ≤ ∑ k, F.k.m k t := Finset.sum_nonneg fun k _ => F.k.pos k t ht
  have hab := (le_add_of_nonneg_right hk).trans ht₁
  have h₁ := (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => F.d.pos i t ht)).trans hab
  have h₂ := (le_add_of_nonneg_left (Finset.sum_nonneg fun l _ => F.a.pos l t ht)).trans hab
  exact Eventually.of_forall fun x hx => (hp x hx).active hg hc hres ht hh he rfl
    h₁ h₂ rfl hε hcol (hscale x) hs'.1 hs'.2.1 hs'.2.2

end Glass.LeafTable
