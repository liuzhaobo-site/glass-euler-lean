import GraphSweep12

/-! (4.5) for two actual front tracking histories, with independent step
sizes, labels, support windows and number of jumps. The common graph
can reach either time endpoint. All integrability facts are derived. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace Glass.Evolution12.Run.Graph
open New12
variable {G : FrontHistory} {γ X δ C S D B M h κ L : ℝ} {K : Set (ℝ × ℝ × ℝ)}
  {U : Path} {Γ : ℝ → ℝ}

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {t x : α → ℝ}

theorem slab_integrable (ht : Measurable t) (hx : Measurable x)
    (a : SlabData) (γ : ℝ) :
    Integrable (fun z => slabProfile γ a (t z) (x z)) μ := by
  let J := fun z => (Finset.univ.filter fun j => slabPos a (t z) j ≤ x z).card
  have hj : Measurable J := by
    simp only [J, Finset.card_filter]
    exact Finset.measurable_fun_sum _ fun j _ =>
      Measurable.ite (measurableSet_le
        (measurable_const.add (measurable_const.mul ht)) hx) measurable_const measurable_const
  have hm : Measurable (fun z => slabProfile γ a (t z) (x z)) :=
    (measurable_of_countable (slabState γ a)).comp hj
  refine Integrable.of_bound hm.aestronglyMeasurable
    (∑ i ∈ Finset.range (a.m+1), ‖slabState γ a i‖) (ae_of_all _ fun z => ?_)
  have hJ : J z ≤ a.m := by
    simpa using (Finset.card_filter_le Finset.univ (fun j => slabPos a (t z) j ≤ x z))
  exact Finset.single_le_sum (f := fun i => ‖slabState γ a i‖) (fun _ _ => norm_nonneg _)
    (show J z ∈ Finset.range (a.m+1) from Finset.mem_range.mpr (Nat.lt_succ_of_le hJ))

theorem eval_integrable (he : G.Evolves γ δ M B S K (reference γ) U)
    (ht : Measurable t) (hx : Measurable x) (h : ∀ᵐ z ∂μ, t z ∈ Icc 0 8) :
    Integrable (fun z => U (t z) (x z)) μ := by
  classical
  have hs (n : ℕ) (hn : n ≤ G.N) :
      ∃ F : α → State, Integrable F μ ∧
        ∀ z, t z ∈ Icc (G.t 0) (G.t (n+1)) → F z = U (t z) (x z) := by
    induction n with
    | zero =>
      refine ⟨_,slab_integrable ht hx (G.b 0) γ,?_⟩
      intro z hz
      rw [((he.2.2.2.2 0 hn).1 _ hz).2]
    | succ n ih =>
      obtain ⟨F,hF,hF'⟩ := ih (by omega)
      let A := {z | t z ≤ G.t (n+1)}
      have hm : MeasurableSet A := measurableSet_le ht measurable_const
      let R := fun z => slabProfile γ (G.b (n+1)) (t z) (x z)
      have hR : Integrable R μ := slab_integrable ht hx _ _
      refine ⟨A.piecewise F R,Integrable.piecewise hm.nullMeasurableSet
        hF.integrableOn hR.integrableOn,?_⟩
      intro z hz
      by_cases hy : t z ≤ G.t (n+1)
      · rw [piecewise_eq_of_mem _ _ _ (show z ∈ A from hy)]
        exact hF' z ⟨hz.1,hy⟩
      rw [piecewise_eq_of_notMem _ _ _ (show z ∉ A from hy)]
      exact congrFun (((he.2.2.2.2 (n+1) hn).1 (t z) ⟨(not_le.mp hy).le,hz.2⟩).2.symm) _
  obtain ⟨F,hF,hF'⟩ := hs G.N le_rfl
  apply hF.congr
  filter_upwards [h] with z hz
  exact hF' z (by rwa [he.2.2.1,he.2.2.2.1])

end

private theorem average {d e g : ℝ} {f : ℝ → ℝ}
    (hh : 0 < h) (hh' : h ≤ 4) (hg : g ∈ Icc 0 8)
    (hi : Integrable f (dx 8)) (hf : ∀ t, 0 ≤ f t)
    (hd : ∀ t ∈ Ioo (0:ℝ) 8, |t-g| ≤ h → d ≤ e + f t) :
    d ≤ e + h⁻¹ * ∫ t, f t ∂dx 8 := by
  let a := if g ≤ 4 then g else g-h
  have ha : 0 ≤ a ∧ a+h ≤ 8 ∧ a ≤ g ∧ g ≤ a+h := by
    unfold a
    split <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith [hg.1,hg.2]
  have hsub : Ioo a (a+h) ⊆ Ioo (0:ℝ) 8 := Ioo_subset_Ioo ha.1 ha.2.1
  have hc : IntegrableOn (fun _ : ℝ => d-e) (Ioo a (a+h)) := integrableOn_const (by simp)
  have hi' : IntegrableOn f (Ioo (0:ℝ) 8) := hi
  have hcmp : (∫ _ in Ioo a (a+h), d-e) ≤ ∫ t in Ioo (0:ℝ) 8, f t := by
    refine (setIntegral_mono_on hc (hi'.mono_set hsub) measurableSet_Ioo ?_).trans
      (setIntegral_mono_set hi' (ae_of_all _ hf) hsub.eventuallySubset)
    intro t ht
    have hnear : |t-g| ≤ h := by
      rw [abs_le]
      constructor <;> linarith [ha.2.2.1,ha.2.2.2,ht.1,ht.2]
    linarith only [hd t (hsub ht) hnear]
  rw [setIntegral_const,Real.volume_real_Ioo_of_le (le_add_of_nonneg_right hh.le),
    add_sub_cancel_left,smul_eq_mul] at hcmp
  rw [add_comm,← sub_le_iff_le_add,inv_mul_eq_div,le_div_iff₀' hh]
  exact hcmp



variable {G' : FrontHistory} {V : Path} {δ' X' C' M' B' : ℝ}
  {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] {m n : ℕ}

theorem actual_estimate (hg : 1 < γ) (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧
    ∀ {G G' : FrontHistory} {U V : Path} {δ X C S M B δ' X' C' M' B' L κ h : ℝ}
      {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
      {m n : ℕ} {Γ : ℝ → ℝ}
      (r : Run G ι γ X δ C S K m) (q : Run G' ν γ X' δ' C' S K n),
      G.Evolves γ δ M B S K (reference γ) U →
      G'.Evolves γ δ' M' B' S K (reference γ) V →
      0 ≤ S → 0 < κ → 0 < h → h ≤ 4 →
      Measurable Γ → (∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8) →
      Slope G Γ κ → Slope G' Γ κ →
      l1 L (graphTrace Γ U) (graphTrace Γ V) ≤
        D * (S/κ) * (2*h * (r.total+q.total)) +
        h⁻¹ * ∫ t in Ioo (0:ℝ) 8, l1 L (U t) (V t) := by
  obtain ⟨D,hD,env⟩ := envelope hg hK
  refine ⟨D,hD,?_⟩
  intro G G' U V δ X C S M B δ' X' C' M' B' L κ h ι ν _ _ _ _ m n Γ r q
    he he' hS hk hh hh' hΓ hΓ' hf hf'
  obtain ⟨A,hA,_,hA',hU⟩ := env r hk hS hh.le hf.secants hΓ' he
  obtain ⟨B,hB,_,hB',hV⟩ := env q hk hS hh.le hf'.secants hΓ' he'
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx 8) := by unfold dx; infer_instance
  have hx : ∀ᵐ x ∂dx L, x ∈ Ioo 0 L := ae_restrict_mem measurableSet_Ioo
  have hy : ∀ᵐ x ∂dx L, Γ x ∈ Icc 0 8 := hx.mono hΓ'
  have hu : Integrable (graphTrace Γ U) (dx L) := eval_integrable he hΓ measurable_id hy
  have hv : Integrable (graphTrace Γ V) (dx L) := eval_integrable he' hΓ measurable_id hy
  have ht' : ∀ᵐ z : ℝ × ℝ ∂(dx 8).prod (dx L), z.1 ∈ Ioo (0:ℝ) 8 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have ht : ∀ᵐ z : ℝ × ℝ ∂(dx 8).prod (dx L), z.1 ∈ Icc (0:ℝ) 8 :=
    ht'.mono (fun _ h => Ioo_subset_Icc_self h)
  let F := fun z : ℝ × ℝ => ‖U z.1 z.2 - V z.1 z.2‖
  have hF : Integrable F ((dx 8).prod (dx L)) :=
    ((eval_integrable he measurable_fst measurable_snd ht).sub
      (eval_integrable he' measurable_fst measurable_snd ht)).norm
  have hs : (∫ x, ∫ t, F (t,x) ∂dx 8 ∂dx L) =
      ∫ t in Ioo (0:ℝ) 8, l1 L (U t) (V t) := by
    rw [← integral_prod_symm F hF,integral_prod F hF]
    rfl
  have hi' := hF.integral_prod_right.const_mul h⁻¹
  refine (integral_mono_ae (hu.sub hv).norm ((hA.add hB).add hi') ?_).trans ?_
  · filter_upwards [hF.prod_left_ae,hx] with x h₃ hx
    refine average hh hh' (hΓ' x hx) h₃ (fun _ => norm_nonneg _) ?_
    intro t ht hd
    have h₄ := hU x hx t ht hd
    have h₅ := hV x hx t ht hd
    have h₆ := norm_sub_le_norm_sub_add_norm_sub (U (Γ x) x) (U t x) (V (Γ x) x)
    have h₇ := norm_sub_le_norm_sub_add_norm_sub (U t x) (V t x) (V (Γ x) x)
    rw [norm_sub_rev (V (Γ x) x)] at h₅
    change ‖U (Γ x) x - V (Γ x) x‖ ≤ A x + B x + ‖U t x - V t x‖
    linarith only [h₄,h₅,h₆,h₇]
  · rw [integral_add' (hA.add hB) hi',integral_add' hA hB,integral_const_mul,hs,mul_add]
    refine (add_le_add (add_le_add hA' hB') le_rfl).trans_eq ?_
    ring

end Glass.Evolution12.Run.Graph
