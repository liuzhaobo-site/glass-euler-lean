import BoxBack12
import CombinedCredit12
import Ordered12
import MeshChoice12

/-! Verification of the charging estimate on every sufficiently fine
mesh. The threshold for the incoming strength is independent of n, m,
the common domain, and the constant in the single-cell bound. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted.RateMap
open Rank Layout
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ : ℝ} {H₀ φ : ℝ → ℝ}

set_option maxHeartbeats 650000 in
theorem charge_law (hg : 1 < γ) (hH : 2048 ≤ H) (hc : IsCutProfile H₀) (φ : ℝ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {b σ C : ℝ}, 0 < b → b ≤ ε → 0 < σ → 0 < C →
    ∀ n m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop,
      n+1 ≤ k ∧ meshWidth 0 ((n+1)*k) ≤ routeResolution H m ∧
      meshWidth 0 ((n+1)*k) ≤ 1/(m:ℝ) ∧
      ChargeLaw γ H b σ (2*targetCoeff+1) C H₀ φ m ((n+1)*k) := by
  have hh : 0 ≤ H := by linarith
  have h₀ : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  obtain ⟨δ,A,T,cal⟩ := calibration hg h₀
  obtain ⟨η,hη,hu⟩ := uniform_columns hg (show reference γ 1 = 0 from rfl) hh
  have hδ := cal.2.1
  have hT := cal.2.2.2.1
  obtain ⟨s,hs,close⟩ := closes_small hg hT
  let Q := spendCoeff (stateMatrix γ (reference γ) 0 0) T
  let B := 2*T/(stateMatrix γ (reference γ) 0 0)
  have hQ : 0 < Q := by unfold Q spendCoeff; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨min (min (η/4) (δ/8)) (min (1/96) (min (1/(192*Q))
    (min (1/(32*B)) (s/4)))),by positivity,?_⟩
  intro b σ C hb hb' hσ hC n m hm
  simp only [le_min_iff] at hb'
  have h₁ : 24*Q*(4*b) < 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 192*Q)).mp hb'.2.2.1]
  have h₂ : 8*B*(4*b) ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 32*B)).mp hb'.2.2.2.1]
  have h₃ : 4*b ≤ s := by linarith only [hb'.2.2.2.2]
  have hV : 0 < 4*b := by positivity
  have hV' : 4*b ≤ 1/24 := by linarith only [hb'.2.1]
  have hδ' : 2*(4*b) ≤ δ := by linarith only [hb'.1.2]
  have hvc : UniformColumns γ H (4*b) (reference γ) :=
    hu (4*b) ⟨hV.le,by linarith only [hb'.1.1]⟩
  filter_upwards [mesh_choice n hh hm (by positivity : 0 < σ*b^3) hC] with k h
  obtain ⟨hk,hk',hr,hw,hf,htail⟩ := h
  refine ⟨hk',hr,hw,?_⟩
  intro κ _ L z P F W A₀ D₀ e hm' hz g ho hbnd ha hd hP hstart _hmain htarget hpass hW hcap
  have hN : 0 < (n+1)*k := by positivity
  have hmass : bandsMass F.a F.d F.k H ≤ 2*(4*b) := by linarith only [hbnd,hb]
  have hv (s) (_ : s ∈ Ico 0 H) (l) : F.v s (la l) ∈ Icc (1/2:ℝ) (3/2) := by
    constructor <;> linarith only [abs_le.mp (ha s l)]
  have hi (s) (_ : s ∈ Ico 0 H) (i) : F.v s (ld i) ∈ Icc (-3/2:ℝ) (-1/2) := by
    constructor <;> linarith only [abs_le.mp (hd s i)]
  have ht := (g.update hg hh hc cal ho hV hvc hδ' hmass hv hi).table hc hh
  have site := ht.sites hc (fun _ => rfl)
  have f := site.finite hg hc hh hT ⟨hV,hV'⟩ h₁ hvc
  have q := (f.bounds hh hV hT h₁).2.1
  have hlist (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) :
      ∃ j ∈ first D₀, (∀ t, F.d.X j t = P t i) ∧ F.d.X j 0 = H/2+32*z i := by
    let j : Fin m := ⟨i-1,by omega⟩
    rw [show i = j.val+1 by change i = (i-1)+1; omega]
    exact ⟨D₀.symm (.inl j),by simp [first_iff],hP j,hstart j⟩
  have hlisted : Listed F m P := by
    intro i hi hi'
    obtain ⟨j,_,hj,_⟩ := hlist i hi hi'
    exact ⟨j,fun t _ => (hj t).symm⟩
  obtain ⟨U,bad,target⟩ := targets_actual A₀ D₀ e hc hm' hz hN hw hb hσ hW hcap g.plan
    site.speed (fun l t ht => target_upper f site hh hT hV h₁ h₂ l le_rfl ht.1 ht.2)
    (site.ordered hg hc hV' q hlist) hP htarget hpass
  obtain ⟨hsmall,hlast⟩ := htail (F.a.total H) (q.ta.trans (by linarith only [hV']))
  have hδ₀ : 0 ≤ tailFactor m 1 C (exp 1) (σ*b^3) * √(meshWidth 0 ((n+1)*k)) := by
    unfold tailFactor cellFactor
    positivity
  refine combined_credit hg hc cal hh ⟨hV,by linarith only [hV']⟩ h₁ (close hV h₃) hf
    g f site ?_ (fun _ => rfl) hlisted (by positivity) hδ₀ hsmall hlast target
  intro u hsu
  have he := right_mem_Icc.mpr hh
  have hctrl := hvc he (g.motion.preliminary he hV hmass)
  have h := Ico_subset_Icc_self hsu
  have hm' := (bandsMass_mono F.a F.d F.k h he h.2).trans hmass
  obtain ⟨hla,hld⟩ := g.motion.fields h hm'
  exact ⟨(hctrl u h).1,(hctrl u h).2,hm',
    fun l => ⟨by rw [abs_of_nonneg (hla l).1]; exact (hla l).2.trans hδ',
      (g.motion.left u h l).2⟩,
    fun i => ⟨by rw [abs_of_nonneg (hld i).1]; exact (hld i).2.trans hδ',
      (g.motion.right u h i).2⟩,
    g.motion.fixed u h,hv u hsu,hi u hsu⟩

end Glass.Reverse12.Weighted.RateMap
