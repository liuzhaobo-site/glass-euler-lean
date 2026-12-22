import Paper.Sections.TrialUpdate
import Paper.Sections.MeshSlices
import Paper.Sections.MeshAssignments
import Paper.Sections.TrialBudget

/-! §§6.1 and 8.5. A fixed point now only needs the lower bounds for
the stationary density in the prescribed cells to give ReverseEndpoint. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α]
    {J : Finset ι} {n N : ℕ} {c b : ℝ}

def Assigned (F : TrialRun ι κ ν α n H) (J : Finset ι) : Prop :=
  ∃ (y : ν → ℝ) (O : Finset κ) (φ : ℝ → ℝ) (w : ℝ),
    (∀ r, y r ∈ Icc (-(1:ℝ)/8) (9/8)) ∧
    MeshAssignments F.a F.d F.k F.P y J O φ w F.τ F.y

def Prescribed (F : TrialRun ι κ ν α n H) (W : Weights N c b) : Prop :=
  ∀ i : Fin (10*N), ∀ x ∈ meshCell 0 N i.val, x ∈ Ioo 0 1 →
    W.val i / meshWidth 0 N ≤ bandDensity F.k.X F.k.m F.k.φ H x

theorem run_endpoint (hg : 1 < γ) (hH : 512 ≤ H) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α]
      {n N : ℕ} {J : Finset ι} {F : TrialRun ι κ ν α n H} {z : Slot J n α}
      {W : Weights N c b}, F.Valid γ (reference γ) c b →
      Assigned F J → F.Initial J z → F.update J c b = z →
      TimeContinuous 1 H F.U → Prescribed F W →
      SliceEq 1 (F.U 0) (const (reference γ)) ∧
      Budget 1 H (reference γ) (C*b) F.U ∧
      EntropyBudget γ 1 H (reference γ) (C*b^3) F.U ∧ ReverseEndpoint γ C b W (F.U H) := by
  have hH' : 0 ≤ H := by linarith
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  have hz : reference γ 1 = 0 := by rfl
  obtain ⟨η,A,hη,hA,ht⟩ := trial_bound hg hp hz hH'
  obtain ⟨δ,hδ,hs⟩ := mesh_slices hg hz hH
  obtain ⟨s,E,D,hs',hE,_,hb⟩ := generation_budget hg hz hH'
  let C := E+1331*A
  have hC : 0 < C := by unfold C; positivity
  refine ⟨min s (min 1 (min (η/11) (δ/11))),C,by positivity,hC,?_⟩
  intro b h c hc ι κ ν α _ _ _ _ n N J F z W hv hplan hi hf htime hw
  have hb' := h.1
  have hb'' := h.1.le
  obtain ⟨hbs,hb₁,hbη,hbδ⟩ := show b ≤ s ∧ b ≤ 1 ∧ b ≤ η/11 ∧ b ≤ δ/11 by
    simpa only [le_min_iff] using h.2
  obtain ⟨h₀,hQ,_⟩ := hb b ⟨hb'',hbs⟩ c hc.2 n hv.motion hv.rows hv.ba hv.bd hv.bk
    hv.eq hv.init
  obtain ⟨y,O,φ,w,hy,hm⟩ := hplan
  obtain ⟨hx,hc',_⟩ := F.fixed z hi hf
  have hmesh := hm.plan hx
  obtain ⟨_,hsl,_⟩ := hs (11*b) ⟨by positivity,by linarith⟩ hv.motion hv.rows
    hv.ba hv.bd hv.bk hv.eq h₀ hmesh hc' hy
  obtain ⟨data,_⟩ := MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk
  have ht' := ht (11*b) ⟨by positivity,by linarith⟩ hv.motion data hv.eq h₀ hv.init.1
  have hd := hsl.2.2.2.1
  refine ⟨ae_restrict_of_forall_mem measurableSet_Ioo (hsl.2.1 hp),?_,?_,?_⟩
  · refine budget_mono (r := A*(11*b)) ⟨htime,fun t h => (ht' t h).2.2 1⟩ ?_
    calc A*(11*b) = (11*A)*b := by ring
         _ ≤ C*b := mul_le_mul_of_nonneg_right (by unfold C; linarith) hb''
  · intro t h
    refine Eventually.of_forall fun x => ((ht' t h).1 x).trans ?_
    calc A*(11*b)^3 = (1331*A)*b^3 := by ring
         _ ≤ C*b^3 := mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)
  have hmem := right_mem_Icc.mpr hH'
  obtain ⟨hreg,hsp⟩ := hmesh.stationary_regular hH' hy hmesh.kernel.smooth
  exact reverse_endpoint hg (fun x _ => hv.motion.physical H hmem x) (fun _ _ => rfl)
    hd hreg (fun x => Finset.sum_nonneg fun r _ => F.k.density_pos hmem x r)
    hsp (hQ.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))) hw

end Glass
