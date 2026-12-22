import ActiveRows12
import LabelLower12

/-! For each assigned pair the spatial source is the actual solved
contact coefficient restricted to the open receiving cell. All pairs
use the same total source of that cell. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted.RateMap
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V W T K t x δ A : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H}
    {S : Finset κ} {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y : ν → ℝ}
    {J : Finset (Fin L)} {M : Schedule H N S J} {hN : 0 < N}
    {D : Fin L → κ → ℝ}

def receiving (F : MeshRun (Fin L) κ ν N n H) (T : ℝ) (v : ν) (t x : ℝ) :=
  (F.P t x).rate (lk v) + allowance F.k F.a F.d v (36*T) t x

def cellBirth (F : MeshRun (Fin L) κ ν N n H) (T : ℝ) (v : ν) (t : ℝ) :=
  ∫ x, receiving F T v t x

theorem receiving_nonneg (f : FiniteRun γ V T F H₀ φ r S y)
    (hT : 0 < T) (v : ν) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, 0 ≤ receiving F T v t x := by
  obtain ⟨_,_,_,rows⟩ := f.fixed
  filter_upwards [rows,ae_restrict_mem measurableSet_Icc] with t ht h
  filter_upwards [ht] with x hx
  obtain ⟨Q,_,_,_,he,hr,_,_,hy,_⟩ := hx
  rw [receiving,he]
  refine le_trans ?_ (protected_contact hr (F.a.density_pos h x) (F.d.density_pos h x)
    (F.k.density_pos h x) (exp_pos _) hT.le v)
  split
  · exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => hy l i
  exact le_rfl

theorem receiving_balance (f : FiniteRun γ V T F H₀ φ r S y)
    (hH : 0 ≤ H) (hT : 0 < T) (hv : 0 < V)
    (hs : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (hK : 8*(36*T)*V ≤ K) (v : ν) :
    ∃ R, StationaryBalance K H (F.k.m v) R (cellBirth F T v) := by
  obtain ⟨spend,q,_⟩ := f.bounds hH hv hT hs
  exact (rate_allowance F.k F.a F.d v (fun h => by cases h) (fun h => by cases h)
    hH (by positivity : 0 ≤ 36*T) hK q.ta q.td f.bk
    (fun t ht => (f.balances hH hT t ht).2.2 v)
    (fun t x => (F.P t x).rate (lk v)) (spend.rate_slices.mono fun _ h => h (lk v))
    (fun _ => rfl) (receiving_nonneg f hT v)).2

theorem single_data (ho : F.Observables γ)
    (he : ∀ s ∈ Ico 0 H, Slice γ W (stateMatrix γ (reference γ) 0 0) δ F s) :
    TrialData γ H W (stateMatrix γ (reference γ) 0 0) δ (fun _ : Unit => F) H₀ S := by
  refine ⟨fun _ => ho,fun _ => he,continuous_const,?_,
    fun _ => Eventually.of_forall fun _ => continuousAt_const,
    fun _ _ => Eventually.of_forall fun _ => continuousAt_const,
    fun _ _ => Eventually.of_forall fun _ => continuousAt_const,
    fun _ _ => Eventually.of_forall fun _ => continuousAt_const,
    fun _ _ _ => Eventually.of_forall fun _ => continuousAt_const⟩
  have den {ι : Type} {j : SpeedBand} (a : TrialBand ι j H) (i : ι) :
      ContinuousOn (fun p : Unit × ℝ × ℝ => a.labelDensity p.2.1 p.2.2 i)
        (univ ×ˢ (Icc (0:ℝ) H ×ˢ Icc (-1/8:ℝ) (9/8))) := by
    have ht : MapsTo (fun p : Unit × ℝ × ℝ => p.2.1)
        (univ ×ˢ (Icc (0:ℝ) H ×ˢ Icc (-1/8:ℝ) (9/8))) (Icc 0 H) := fun _ h => h.2.1
    exact ((a.cont i).comp continuous_snd.fst.continuousOn ht).mul
      ((a.shape i).comp_continuousOn (continuous_snd.snd.continuousOn.sub
        ((a.lip i).continuousOn.comp continuous_snd.fst.continuousOn ht)))
  rintro ((l|i)|k)
  · exact den F.a l
  · exact den F.d i
  exact den F.k k

theorem assigned_source (hg : 1 < γ) (hc : IsCutProfile H₀)
    (cal : Calibrated γ (stateMatrix γ (reference γ) 0 0) δ A T)
    (hh : 0 ≤ H) (hv : 0 < V) (hw : W ∈ Icc (0:ℝ) (1/4))
    (hs : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (f : FiniteRun γ V T F H₀ φ r S y)
    (g : Fixed γ V F H₀ φ r S y J M D)
    (he : ∀ s ∈ Ico 0 H, Slice γ W (stateMatrix γ (reference γ) 0 0) δ F s)
    (v : Fin (10*N)) (l : Fin L) (i : κ) (hi : i ∈ S) (flag : D l i = 1) :
    let w := meshWidth 0 N
    ∀ᵐ t ∂volume.restrict (Icc 0 H),
      ∃ P : ℝ → ℝ, Integrable P ∧ (∫ x, P x) ≤ cellBirth F T (r v) t ∧
        ∀ᵐ x, 0 ≤ P x ∧ (|x-meshCenter N v| < w/2 → x + |t-H/2|/2 ≤ H/8 →
          leafShape φ (w^5) (x-F.a.X l t)*leafShape φ (w^5) (x-F.d.X i t) ≠ 0 →
          ActiveAD γ (stateMatrix γ (reference γ) 0 0) A (F.a.m l t) (F.d.m i t)
            (leafShape φ (w^5) (x-F.a.X l t)) (leafShape φ (w^5) (x-F.d.X i t)) (P x)) := by
  intro w
  have hT := cal.2.2.2.1
  have hf := g.fine.trans (min_le_left _ _)
  obtain ⟨spend,_,_⟩ := f.bounds hh hv hT hs
  obtain ⟨_,family⟩ := (single_data (H₀ := H₀) (S := S) f.obs he).family hg hc cal
    g.flag hf r M g.mesh
  let d := meshData γ F H₀ r M g.mesh D
  have hmeas : Measurable (fun z => (d z).book.yad l i) := (family.ad_rates l i).2.meas ()
  have hmem : ∀ᵐ t ∂volume.restrict (Icc 0 H), t ∈ Ico 0 H := by
    rw [← restrict_Ico_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ico
  filter_upwards [hmem,spend.rate_slices,(allowance_integrable F.k F.a F.d (r v) (36*T)).prod_right_ae,
    receiving_nonneg f hT (r v)] with t ht hrate hallow hn
  let G := {x : ℝ | |x-meshCenter N v| < w/2}
  have hGc : Continuous (fun x : ℝ => |x - meshCenter N v|) := by fun_prop
  have hG : MeasurableSet G := (isOpen_lt hGc (continuous_const (y := w/2))).measurableSet
  let P := G.indicator (fun x => (d (t,x)).book.yad l i)
  have hiP : Measurable P := (hmeas.comp (measurable_const.prodMk measurable_id)).indicator hG
  have hdom : ∀ᵐ x, 0 ≤ P x ∧ P x ≤ receiving F T (r v) t x := by
    filter_upwards [hn] with x hx
    by_cases h : x ∈ G
    · obtain ⟨_,hidx⟩ := localIndex_interior g.mesh v h
      have ht' := Ico_subset_Icc_self ht
      have hr := calculated_rows (x := x) (r := r) (M := M) (hN := g.mesh) hg hc cal g.flag ht (he t ht) hf
      have hy (j k) : 0 ≤ (d (t,x)).book.yad j k :=
        (ad_contact hg hc hT ht' hw (he t ht).mass f.motion (he t ht).control hr
          (fun _ m hm => routes_skip (x := x) M g.mesh H₀ F.d.X ht m hm)
          (by intro j k; simp only [meshData]; split <;> simp) j k).1
      rw [show P x = _ from indicator_of_mem h (fun z => (d (t,z)).book.yad l i)]
      refine ⟨hy l i,?_⟩
      have hc₀ := protected_contact hr (F.a.density_pos ht' x) (F.d.density_pos ht' x)
        (F.k.density_pos ht' x) cal.1 hT.le (r v)
      have hdest : (d (t,x)).book.dest = r v := congrArg r hidx
      rw [ite_eq_left hdest] at hc₀
      rw [receiving,show (F.P t x).rate = _ from g.representative (t,x)]
      exact (Finset.single_le_sum (f := fun j => (d (t,x)).book.yad l j)
        (fun j _ => hy l j) (Finset.mem_univ i)).trans
        ((Finset.single_le_sum (f := fun j => ∑ k, (d (t,x)).book.yad j k)
          (fun j _ => Finset.sum_nonneg fun k _ => hy j k) (Finset.mem_univ l)).trans hc₀)
    rw [show P x = 0 from indicator_of_notMem h _]
    exact ⟨le_rfl,hx⟩
  have hiR : Integrable (receiving F T (r v) t) := (hrate (lk (r v))).add hallow
  have hint := hiR.mono' hiP.aestronglyMeasurable
    (hdom.mono fun x h => (Real.norm_of_nonneg h.1).trans_le h.2)
  refine ⟨P,hint,integral_mono_ae hint hiR (hdom.mono fun _ h => h.2),?_⟩
  filter_upwards [hdom] with x hx
  refine ⟨hx.1,?_⟩
  intro hi₀ gate _
  have h : x ∈ G := hi₀
  rw [show P x = _ from indicator_of_mem h (fun z => (d (t,z)).book.yad l i)]
  exact calculated_designated (r := r) (M := M) (hN := g.mesh) hg hc cal g.flag ht
    (he t ht) hf f.plan l i hi flag ⟨(localIndex_interior g.mesh v hi₀).1,gate⟩

end Glass.Reverse12.Weighted.RateMap
