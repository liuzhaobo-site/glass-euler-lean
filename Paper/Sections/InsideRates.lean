import Paper.Sections.InsideDesignated
import Paper.Sections.MeshVolume

/-! §9.1. A uniform pointwise bound on the source of stationary labels.
There are two compatibility conditions in addition to BookEquations:
no extraneous designation and the actual cut weights for the left columns.
The mesh and the label sets are chosen after both constants. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Classical
namespace Glass
set_option backward.isDefEq.respectTransparency false

variable {H γ : ℝ} {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}

def InsideRows (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (tag : CellTag (Fin L) N n)
    (i : Fin (n+1) → Fin (10*N) → κ) (H₀ : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    (∀ l d, (F.P t x).D l d ≤ assignedFlag tag i l d) ∧
    ∃ M W Tad Tak Tkd adOn akOn kdOn,
      SliceColumns F.a F.d F.k (F.P t x) γ t (fun y => stateMatrix γ (F.U t y)) M ∧
      (F.P t x).Equations γ (stateMatrix γ (F.U t x) 0 0)
        (fun e => bandsQ F.a F.d F.k t e x) (F.v t) (F.R t) M W Tad Tak Tkd adOn akOn kdOn ∧
      ∀ l, M (la l) = principalColumn γ (-1) (fun y => stateMatrix γ (F.U t y))
        (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0) t) (fun l => F.a.m l t)
        (fun l x => F.a.φ l (x-F.a.X l t)) l

theorem InsideRows.equations {F : MeshRun (Fin L) κ ν N n H}
    {tag : CellTag (Fin L) N n} {i : Fin (n+1) → Fin (10*N) → κ} {H₀ : ℝ → ℝ}
    (hr : InsideRows γ F tag i H₀) :
    BookEquations F.a F.d F.k F.P γ F.U F.v F.R := by
  filter_upwards [hr] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨_,M,W,Tad,Tak,Tkd,adOn,akOn,kdOn,hs,he,_⟩ := hx
  exact ⟨M,W,Tad,Tak,Tkd,adOn,akOn,kdOn,hs,he⟩

private theorem inside_coefficients {h B s E V u v : ℝ}
    (hh : 0 < h) (hB : 0 ≤ B) (hs : 0 ≤ s) (hv : 0 ≤ v) :
    16*s*E*(2*B/h*u) + 8*s*V^2*(2*B/h*v) ≤
      (16*s*(2*B/h))*E*u + (16*s*(2*B/h))*V^2*v := by
  have hm : 0 ≤ 8*s*V^2*(2*B/h*v) := by positivity
  linarith only [hm]

theorem inside_rates (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {φ H₀ : ℝ → ℝ} {S : Finset κ} [Nonempty (↥S)],
      0 < N → F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → F.update J c b = z → PrincipalTable F i S →
      IsCutProfile H₀ → InsideRows γ F tag i H₀ →
      (∀ t ∈ Icc 0 H, ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
        (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t) →
      ∀ j : Fin (n+1), ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l,
      Entered (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
        (waveInside (fun u : S => F.d.X u) H j.val F.a.X) l t → ∀ d,
      0 ≤ (F.P t x).yad l d ∧
      (F.P t x).yad l d ≤
        K * entrySquare (fun u : S => F.d.X u) F.a H₀ (meshWidth 0 N) j.val *
          (F.a.labelDensity t x l * F.d.labelDensity t x d) +
        K * (bandsMass F.a F.d F.k 0)^2 *
          ((if l ∈ lateSet tag j.val then F.a.labelDensity t x l else 0) * F.d.labelDensity t x d) := by
  let h := stateMatrix γ (reference γ) 0 0
  have hh : 0 < h := exp_pos _
  have hp : reference γ 1 = 0 := rfl
  obtain ⟨δ,A,B,hδ,_,hB,hrow⟩ := row_parameters hg hh
  obtain ⟨η,hη,hu⟩ := strength_range hg hp hH hδ h B
  obtain ⟨ρ,_,hρ,_,he⟩ := trial_conclusion hg hp hH
  obtain ⟨τ,hτ,hm⟩ := entry_mass_control hg hH
  have hj := shockCoeff_pos hg
  refine ⟨min 1 (min τ (min (η/11) (ρ/11))),16*shockCoeff γ*(2*B/h),by positivity,
    by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n J tag F W z r i y O φ H₀ S _ hN hv ha hi hz ht hcut hr hsep j
  obtain ⟨hb₁,hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨hbτ,hb''⟩ := le_min_iff.mp hb'
  obtain ⟨hbη,hbρ⟩ := le_min_iff.mp hb''
  let V := bandsMass F.a F.d F.k 0
  have hV : 0 < V := hb.1.trans_le (ha.volume hN hH)
  have h₀ : V ≤ 11*b := by
    have ha' := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc.2).2
    norm_num at ha'
    exact ha'
  have range := hu V ⟨hV.le,by linarith only [h₀,hbη]⟩
  obtain ⟨data,_⟩ := MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk
  obtain ⟨_,strength,hbound,_⟩ := he V ⟨hV.le,by linarith only [h₀,hbρ]⟩
    hv.motion data hv.eq le_rfl
  have hlast := right_mem_Icc.mpr hH
  have sys := hv.motion.preliminary hlast hV hbound
  filter_upwards [hr,ae_restrict_mem measurableSet_Icc] with t hrt hmem
  obtain ⟨hcontrol,hstate⟩ := range.columns hlast sys t hmem
  have hb' := (bandsMass_mono F.a F.d F.k hmem hlast hmem.2).trans hbound
  have hat := (F.a.total_mono hmem hlast hmem.2).trans strength.bands.ta
  filter_upwards [hrt] with x hx
  obtain ⟨hflag,M,W',Tad,Tak,Tkd,adOn,akOn,kdOn,hsl,E,hl⟩ := hx
  have C := hsl.columns hg hmem hb'
  have G := hv.motion.geometry hg hmem range.fields hb' hcontrol (hstate x) C
  intro l hin d
  obtain ⟨hn,hup⟩ := ha.inside_yad hi hz ht hcut hmem (hsep t hmem) hin (hflag l d)
    hg hh hB.le hV.le range.jumps hrow (hm b ⟨hb.1,hbτ⟩ c hc hv) hat G E C hl
  exact ⟨hn,hup.trans (inside_coefficients hh hB.le hj.le
    (mul_nonneg (ite_nonneg (F.a.density_pos hmem x l) le_rfl) (F.d.density_pos hmem x d)))⟩

end Glass
