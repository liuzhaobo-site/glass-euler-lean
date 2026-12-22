import ReverseBudget12

/-! Uniform Lipschitz bounds at fixed mesh, independent of trial-path Lipschitz constants. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped NNReal Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 115000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    {A : X → TrialBand ι i H} {Z : X → ℝ → GasMatrix}



theorem shape_cap (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ x, leafShape φ (w^5) x ≤ R) ∧
      ∀ x, leafShape φ (2*w) x ≤ R := by
  obtain ⟨A,hA⟩ := (leafShape_compact hφ (pow_pos hw 5)).exists_bound_of_continuous
    (leafShape_smooth hφ _).continuous
  obtain ⟨B,hB⟩ := (leafShape_compact hφ (mul_pos two_pos hw)).exists_bound_of_continuous
    (leafShape_smooth hφ _).continuous
  exact ⟨max |A| |B|,le_trans (abs_nonneg _) (le_max_left _ _),
    fun x => (le_abs_self _).trans ((hA x).trans ((le_abs_self _).trans (le_max_left _ _))),
    fun x => (le_abs_self _).trans ((hB x).trans ((le_abs_self _).trans (le_max_right _ _)))⟩

theorem uniform_overlap [Fintype ι] {j : SpeedBand} (F : TrialBand ι i H)
    (G : TrialBand κ j H) {R : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hs : ∀ l x, F.φ l x ≤ R) (hf : F.total H ≤ B) (hg : G.total H ≤ B) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) H), F.overlap G t ≤ B*R*B := by
  filter_upwards [(F.band_product_integrable G).prod_right_ae,
    ae_restrict_mem measurableSet_Icc] with t hi ht
  have hd (x) : (∑ l, F.labelDensity t x l) ≤ B * R := by
    have hm : ∑ l, F.m l t ≤ B := by
      have h := (F.label_total ht).trans ((F.before_total ht).trans hf)
      simpa only [TrialBand.label_mass] using h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hR)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hs l _) (F.pos l t ht)
  have hq := integrable_finsetSum Finset.univ fun l _ => (G.label_spec ht l).2.2
  have he := integral_mono hi (hq.const_mul (B*R)) (fun x =>
    mul_le_mul_of_nonneg_right (hd x) (G.density_nonneg t ht x))
  rw [integral_const_mul,integral_finsetSum _ (fun l _ => (G.label_spec ht l).2.2)] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    ((G.label_total ht).trans ((G.before_total ht).trans hg)) (mul_nonneg hB hR))

omit [TopologicalSpace X] in
theorem clipped_lip {f : X → ℝ × ℝ → ℝ} {v : X} (hf : Integrable (f v) plane)
    {R : ℝ≥0} (hr : ∀ᵐ s ∂volume.restrict (Icc (0:ℝ) H), |∫ x, f v (s,x)| ≤ R)
    (initial : X → ℝ) (back : Bool) :
    LipschitzOnWith R (clipped H back initial f v) (Icc (0:ℝ) H) := by
  let g := fun s => ∫ x, f v (s,x)
  have hi : Integrable g := hf.integral_prod_left
  have eq (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
      clipped H back initial f v t =
      max ((if back then -(∫ s in (0:ℝ)..H, g s) else initial v) +
        ∫ s in (0:ℝ)..t, g s) 0 := by
    have he (u w : ℝ) (hu : u ≤ w) :
        (∫ s in Icc u w, g s) = ∫ s in u..w, g s := by
      rw [intervalIntegral.integral_of_le hu,integral_Icc_eq_integral_Ioc]
    change max (if back then -(∫ s in Icc t H, g s) else initial v + ∫ s in Icc 0 t, g s) 0 = _
    rw [he t H ht.2,he 0 t ht.1,← intervalIntegral.integral_interval_sub_left (a := (0:ℝ)) (b := H) (c := t)
      hi.intervalIntegrable hi.intervalIntegrable]
    split
    · rw [neg_sub,sub_eq_neg_add]
    · rfl
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq,eq s hs,eq t ht]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [add_sub_add_left_eq_sub,intervalIntegral.integral_interval_sub_left
    hi.intervalIntegrable hi.intervalIntegrable,Real.dist_eq,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  have hx : Set.uIoc t s ⊆ Icc (0:ℝ) H :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc ht hs)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hr] with t h
  exact fun hu => by simpa only [Real.norm_eq_abs] using h (hx hu)

omit [TopologicalSpace X] in
theorem uniform_mass_lip {p : TrialBand (Fin L) .a H} {q : TrialBand κ .d H}
    {k : TrialBand ν .k H}
    {f : Labels (Fin L) κ ν → X → ℝ × ℝ → ℝ} {v : X}
    (hf : ∀ e, Integrable (f e v) plane) (hh : 0 < h) (hb : 0 ≤ b)
    {R : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (ha : ∀ l x, p.φ l x ≤ R) (hk : ∀ i x, k.φ i x ≤ R)
    (htotal : bandsMass p q k H ≤ B)
    (hr : ∀ s ∈ Ico (0:ℝ) H, ∀ x, SolvedCell h b (p.labelDensity s x)
      (q.labelDensity s x) (k.labelDensity s x) (fun e => f e v (s,x)))
    (e : Labels (Fin L) κ ν) (initial : X → ℝ) (back : Bool) :
    LipschitzOnWith (spendCoeff h b * (B*R*B + B*R*B + B*R*B)).toNNReal
      (clipped H back initial (f e) v) (Icc (0:ℝ) H) := by
  have hmem : H ∈ Icc (0:ℝ) H := right_mem_Icc.mpr hH
  have hp := p.nonneg_total hmem
  have hq := q.nonneg_total hmem
  have hk' := k.nonneg_total hmem
  unfold bandsMass at htotal
  have hp' : p.total H ≤ B := by linarith
  have hq' : q.total H ≤ B := by linarith
  have hk'' : k.total H ≤ B := by linarith
  have hs : 0 ≤ spendCoeff h b := by unfold spendCoeff; positivity
  have hi' : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ e, Integrable (fun x => f e v (s,x)) :=
    ae_all_iff.mpr fun e => ae_restrict_of_ae (hf e).prod_right_ae
  have hm : ∀ᵐ s ∂volume.restrict (Icc 0 H), s ∈ Ico (0:ℝ) H := by
    rw [← restrict_Ico_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ico
  apply clipped_lip (hf e)
  filter_upwards [hi',hm,(p.band_product_integrable q).prod_right_ae,
    (p.band_product_integrable k).prod_right_ae,(k.band_product_integrable q).prod_right_ae,
    uniform_overlap p q hR hB ha hp' hq',uniform_overlap p k hR hB ha hp' hk'',
    uniform_overlap k q hR hB hk hk'' hq'] with s hsi hsm iad iak ikd had hak hkd
  have hst := Ico_subset_Icc_self hsm
  have he := integral_mono (integrable_finsetSum Finset.univ fun e _ => (hsi e).abs)
    (((iad.add iak).add ikd).const_mul (spendCoeff h b)) (fun x =>
      (hr s hsm x).cost hh hb (p.density_pos hst x) (q.density_pos hst x)
        (k.density_pos hst x))
  rw [integral_finsetSum _ (fun e _ => (hsi e).abs),integral_const_mul,
    integral_add' (iad.add iak) ikd,integral_add' iad iak] at he
  have h₁ : |∫ x, f e v (s,x)| ≤ ∫ x, |f e v (s,x)| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x => f e v (s,x)) (μ := volume)
  have h₂ := Finset.single_le_sum (f := fun j => ∫ x, |f j v (s,x)|)
    (fun j _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ e)
  exact (h₁.trans (h₂.trans he)).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add had hak) hkd) hs).trans (Real.le_coe_toNNReal _))

/-- The modulus is chosen before the compact trial box and before
the speed and mass Lipschitz constants used to define that box. -/
theorem uniform_cap (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hN : 0 < N) (hH : 0 ≤ H) (hB : 0 ≤ B) (c : Calibrated γ h δ a b) :
    ∃ R : ℝ≥0, ∀ {L n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
      {X : Type} [TopologicalSpace X] [CompactSpace X] {S : Finset κ} {J : Finset (Fin L)}
      {V : ℝ} {D : Fin L → κ → ℝ} {G : X → MeshRun (Fin L) κ ν N n H},
      TrialData γ H V h δ G H₀ S → (∀ l i, D l i = 0 ∨ D l i = 1) →
      meshWidth 0 N ≤ launchResolution (Fintype.card S) →
      ∀ (r : Fin (10*N) ≃ ν) (M : Schedule H N S J) (v : X),
        bandsMass (G v).a (G v).d (G v).k H ≤ B →
        (∀ l, (G v).a.φ l = leafShape φ ((meshWidth 0 N)^5)) →
        (∀ i, (G v).k.φ i = leafShape φ (2*meshWidth 0 N)) →
      ∀ e initial back, LipschitzOnWith R
        (clipped H back initial (fun u z =>
          (meshData γ (G u) H₀ r M hN D z).book.jointRate e) v) (Icc (0:ℝ) H) := by
  obtain ⟨R,hR,ha,hk⟩ := shape_cap hφ (mesh_width_pos 0 hN)
  refine ⟨(spendCoeff h b * (B*R*B + B*R*B + B*R*B)).toNNReal,?_⟩
  intro L n κ ν _ _ X _ _ S J V D G g hD hf r M v ht h₁ h₂ e initial back
  obtain ⟨_,family⟩ := g.family hg hc c hD hf r M hN
  refine uniform_mass_lip
    (f := fun e u z => (meshData γ (G u) H₀ r M hN D z).book.jointRate e)
    ?_ c.1 c.2.2.2.1.le hR hB hH
    (fun l x => by rw [h₁]; exact ha x) (fun i x => by rw [h₂]; exact hk x)
    ht ?_ e initial back
  · intro i
    obtain ⟨_,hp⟩ := (family.rates i).packet
    exact hp.dom.mono' (hp.meas v).aestronglyMeasurable (by simpa using hp.bound v)
  intro s hs x
  apply (ready (z := (s,x)) (r := r) (M := M) (hN := hN) hg hc c hD hs
    (g.slices v s hs) hf).cost
  obtain ⟨j,hj⟩ := launchTime_step (mesh_width_pos 0 hN) hs
  let d := meshData γ (G v) H₀ r M hN D (s,x)
  have hw : (d.book.u,d.book.w) = M.routing hN H₀ (G v).d.X (s,x) := rfl
  rw [M.routing_step hN H₀ (G v).d.X (z := (s,x)) hs hj] at hw
  exact M.pairedAt hc hf hj hw


end RateMap
end Glass.Reverse12.Weighted

