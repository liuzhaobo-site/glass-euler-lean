import MeshRate12

/-! A priori estimate on the updated running masses. No balance or fixed-point equation is used. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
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


theorem Data.Ready.cost {d : Data L κ ν} {p : Fin L → ℝ} {q : κ → ℝ} {k : ν → ℝ}
    (e : Data.Ready γ h a b d p q k) (hp : d.book.Paired) :
    SolvedCell h b p q k d.book.jointRate := by
  have hr := e.solve
  have hh : JointBook.JointRules d.book h b p q k d.col d.Tad d.Tak d.Tkd :=
    ⟨hp,hr.flag,hr.ad,hr.ak,hr.kd⟩
  exact hh.costCell

omit [TopologicalSpace X] in
theorem clipped_running {f : X → ℝ × ℝ → ℝ} {v : X} (hf : Integrable (f v) plane)
    (ht : t ∈ Icc (0:ℝ) H) {initial : X → ℝ} (hi : 0 ≤ initial v) (back : Bool) :
    runningMass (clipped H back initial f v) t ≤
      initial v + ∫ s in Icc (0:ℝ) H, ∫ x, |f v (s,x)| := by
  let g := fun s => ∫ x, |f v (s,x)|
  have hn (s) : 0 ≤ g s := integral_nonneg fun _ => abs_nonneg _
  have hh (U : Set ℝ) (hU : U ⊆ Icc 0 H) :
      |∫ s in U, ∫ x, f v (s,x)| ≤ ∫ s in Icc (0:ℝ) H, g s := by
    have he : ∀ s, |∫ x, f v (s,x)| ≤ g s := fun s => by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f v (s,x))
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono hf.integral_prod_left.norm.integrableOn
      hf.abs.integral_prod_left.integrableOn (fun s => by simpa only [Real.norm_eq_abs] using he s)).trans
    exact setIntegral_mono_set hf.abs.integral_prod_left.integrableOn
      (ae_of_all _ hn) (Eventually.of_forall fun _ h => hU h)
  unfold runningMass
  apply csSup_le ((nonempty_Icc.mpr ht.1).image _)
  rintro _ ⟨s,hs,rfl⟩
  unfold clipped
  apply max_le _ (add_nonneg hi (integral_nonneg hn))
  split
  · exact (neg_le_abs _).trans ((hh (Icc s H) (Icc_subset_Icc_left hs.1)).trans
      (le_add_of_nonneg_left hi))
  exact add_le_add_right ((le_abs_self _).trans
    (hh (Icc 0 s) (Icc_subset_Icc_right (hs.2.trans ht.2)))) _

omit [TopologicalSpace X] in
theorem next_mass {p : TrialBand (Fin L) .a H} {q : TrialBand κ .d H} {k : TrialBand ν .k H}
    {f : Labels (Fin L) κ ν → X → ℝ × ℝ → ℝ} {v : X}
    (hf : ∀ e, Integrable (f e v) plane) (hh : 0 < h) (hb : 0 ≤ b)
    (ht : t ∈ Icc (0:ℝ) H) (htotal : bandsMass p q k H ≤ 2*T)
    (hr : ∀ s ∈ Ico (0:ℝ) H, ∀ x, SolvedCell h b (p.labelDensity s x)
      (q.labelDensity s x) (k.labelDensity s x) (fun e => f e v (s,x)))
    (initial : Labels (Fin L) κ ν → X → ℝ) (hi : ∀ e, 0 ≤ initial e v)
    (back : Labels (Fin L) κ ν → Bool) :
    (∑ e, runningMass (clipped H (back e) (initial e) (f e) v) t) ≤
      (∑ e, initial e v) + 24 * spendCoeff h b * T^2 := by
  have hmem : H ∈ Icc (0:ℝ) H := right_mem_Icc.mpr (ht.1.trans ht.2)
  have hs : 0 ≤ spendCoeff h b := by unfold spendCoeff; positivity
  let g := fun e s => ∫ x, |f e v (s,x)|
  have hgi (e) : IntegrableOn (g e) (Icc 0 H) := (hf e).abs.integral_prod_left.integrableOn
  have hsum := integrable_finsetSum Finset.univ fun e _ => hgi e
  have hi' : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ e, Integrable (fun x => f e v (s,x)) :=
    ae_all_iff.mpr fun e => ae_restrict_of_ae (hf e).prod_right_ae
  have hcost : ∀ᵐ s ∂volume.restrict (Icc 0 H), (∑ e, g e s) ≤
      spendCoeff h b * (p.overlap q s + p.overlap k s + k.overlap q s) := by
    have hm : ∀ᵐ s ∂volume.restrict (Icc 0 H), s ∈ Ico (0:ℝ) H := by
      rw [← restrict_Ico_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ico
    filter_upwards [hi',hm,(p.band_product_integrable q).prod_right_ae,
      (p.band_product_integrable k).prod_right_ae,
      (k.band_product_integrable q).prod_right_ae] with s hsi hsm iad iak ikd
    have hst := Ico_subset_Icc_self hsm
    have he := integral_mono (integrable_finsetSum Finset.univ fun e _ => (hsi e).abs)
      (((iad.add iak).add ikd).const_mul (spendCoeff h b)) (fun x =>
        (hr s hsm x).cost hh hb (p.density_pos hst x) (q.density_pos hst x)
          (k.density_pos hst x))
    rw [integral_finsetSum _ (fun e _ => (hsi e).abs),integral_const_mul,
      integral_add' (iad.add iak) ikd,integral_add' iad iak] at he
    exact he
  have iad := p.overlap_integrable q
  have iak := p.overlap_integrable k
  have ikd := k.overlap_integrable q
  have he := integral_mono_ae hsum (((iad.add iak).add ikd).const_mul (spendCoeff h b)) hcost
  rw [integral_finsetSum _ (fun e _ => hgi e),integral_const_mul,
    integral_add' (iad.add iak) ikd,integral_add' iad iak] at he
  have hp := p.nonneg_total hmem
  have hq := q.nonneg_total hmem
  have hk := k.nonneg_total hmem
  unfold bandsMass at htotal
  have h₁ : p.total H ≤ 2*T := by linarith
  have h₂ : q.total H ≤ 2*T := by linarith
  have h₃ : k.total H ≤ 2*T := by linarith
  refine (Finset.sum_le_sum fun e _ => clipped_running (hf e) ht (hi e) (back e)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add le_rfl (he.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (p.cross_bound q (by intro h; cases h) hmem h₁ h₂)
    (p.cross_bound k (by intro h; cases h) hmem h₁ h₃))
    (k.cross_bound q (by intro h; cases h) hmem h₃ h₂)) hs).trans_eq (by ring)))

theorem TrialData.update_mass [CompactSpace X] (g : TrialData γ H V h δ G H₀ S)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (c : Calibrated γ h δ a b)
    {D : Fin L → κ → ℝ} (hD : ∀ l i, D l i = 0 ∨ D l i = 1)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (r : Fin (10*N) ≃ ν) (M : Schedule H N S J) (hN : 0 < N)
    (v : X) (ht : t ∈ Icc (0:ℝ) H)
    (htotal : bandsMass (G v).a (G v).d (G v).k H ≤ 2*T)
    (initial : Labels (Fin L) κ ν → X → ℝ) (hi : ∀ e, 0 ≤ initial e v)
    (back : Labels (Fin L) κ ν → Bool) :
    let Q := fun v z => (meshData γ (G v) H₀ r M hN D z).book
    (∑ e, runningMass (clipped H (back e) (initial e) (fun u z => (Q u z).jointRate e) v) t) ≤
      (∑ e, initial e v) + 24 * spendCoeff h b * T^2 := by
  obtain ⟨_,family⟩ := g.family hg hc c hD hf r M hN
  refine next_mass (f := fun e u z => (meshData γ (G u) H₀ r M hN D z).book.jointRate e)
    ?_ c.1 c.2.2.2.1.le ht htotal ?_ initial hi back
  · intro e
    obtain ⟨_,hp⟩ := (family.rates e).packet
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

