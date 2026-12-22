import JointFixed12
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap


variable {a b δ : ℝ}



variable {C K σ c₀ c G R : ℝ} {n' : ℕ} {m p₀ : ℕ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ}
    {W : Fin (10*N) → ℝ} {flags : Fin L → κ → ℝ}
    {E : Type} [NormedAddCommGroup E] {u : Fin (m+1) → E}

/-- Retain the actual terminal state representation, not just its averages. -/
theorem Fixed.gas_traces (f : Fixed γ V F H₀ φ r S y J M flags)
    (g : AssignedGrid γ F H₀ φ r y n' z P W b σ C K a h c₀ G)
    (hg : 1 < γ) (hh : 0 ≤ H) (_hm : 0 < m) (hf : 2 ≤ N) (hsize : N = (m+1)*p₀)
    (h0 : Exterior F 0) (hH : Exterior F H)
    (hsmall : (1+C)*σ*(amountCoeff γ h c₀ G)⁻¹ ≤ 1)
    (hbase : ∀ i : Fin (10*(m+1)*p₀),
      meshWeights p₀ c b (meanJumps u) i ≤ W (i.cast (by rw [hsize,Nat.mul_assoc])))
    (hcontact : (∑ i, F.k.m (r i) H) ≤ R*b^6) :
    SliceEq 1 (F.U 0) (const (reference γ)) ∧
    ∃ (Z : ℝ → ℝ) (q v : ℝ), SliceEq 1 (F.U H) (fun x => gasState γ q v (Z x)) ∧
      Differentiable ℝ Z ∧ Antitone Z ∧ eVariationOn Z univ ≤ ENNReal.ofReal (R*b^6) ∧
      ∀ i : Fin (10*(m+1)*p₀), ∀ x ∈ meshCell m p₀ i.val, x ∈ Ioo (0:ℝ) 1 →
        meshWeights p₀ c b (meanJumps u) i / meshWidth m p₀ ≤ -deriv Z x := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  have hi := f.motion.initial_physical hg hp hh h0.1 h0.2 (fun i => (f.plan.stationary i).1)
  have ht : H ∈ Icc (0:ℝ) H := right_mem_Icc.mpr hh
  let mass := fun i : Fin (10*N) => F.k.m (r i) H
  let Q := meshStationary N φ mass
  have he (x : ℝ) : bandDensity F.k.X F.k.m F.k.φ H x = Q x := by
    unfold bandDensity Q meshStationary
    rw [← Equiv.sum_comp r (fun i => F.k.m i H * F.k.φ i (x-F.k.X i H))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(f.plan.stationary _).2.1,(f.plan.stationary _).2.2 _ ht,g.centers]
  have hn (i) : 0 ≤ mass i := F.k.pos _ _ ht
  obtain ⟨hc,hq,hs,_,hint⟩ := meshStationary_spec (m := mass) f.plan.kernel hf hn
  let s := entropy γ (F.U H (1/2)) + ∫ t in (0:ℝ)..1/2, Q t
  have hval : entropy γ (F.U H (1/2)) = entropyPrimitive s Q (1/2) := by
    simp [entropyPrimitive,s]
  obtain ⟨hd,ha,_,_,hq',hv⟩ := entropy_primitive s hc hq (subset_closure.trans hs)
    (hint.trans_le hcontact)
  have hder := f.motion.terminal_state hh hH.1 hH.2
  simp only [he] at hder
  obtain ⟨q,v,hU⟩ := stationary_slice_anchor (U := F.U H) (Q := Q) hg (fun x _ => f.motion.physical H ht x)
    (fun _ _ => rfl) hder (by norm_num : (1/2:ℝ) ∈ Ioo 0 1)
    hval (fun x _ => entropyPrimitive_deriv s hc.continuous x)
  have hg₀ : SliceEq 1 (F.U H) (fun x => gasState γ q v (entropyPrimitive s Q x)) := by
    unfold SliceEq dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hU x hx
  refine ⟨?_,_,q,v,hg₀,hd.differentiable (by simp),ha,hv,?_⟩
  · unfold SliceEq dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hi x hx
  intro i x hx _
  have hδ : meshWidth 0 N = meshWidth m p₀ := by
    rw [hsize]
    unfold meshWidth
    push_cast
    ring
  have hx' : x ∈ meshCell 0 N i.val := by simpa only [meshCell,meshEdge,hδ] using hx
  let j : Fin (10*N) := i.cast (by rw [hsize,Nat.mul_assoc])
  obtain ⟨_,_,e⟩ := g.cell j
  rw [hq',← hδ]
  exact e.terminal_sum (meshCenter N) mass j rfl rfl hn ((meshCenter_half N j).mp hx')
    (g.nonneg j) (hbase i) g.budget.strength g.budget.scale g.budget.total
    g.budget.weightCoeff g.budget.budget hsmall


omit [Fintype κ] [Fintype ν] in
/-- The fixed centre assignment yields a time in the middle of the strip.
This uses the actual speed interval and starting coordinate of a principal. -/
theorem cell_meets
    (g : AssignedGrid γ F H₀ φ r y n' z P W b σ C K a h c₀ G)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n') (j : Fin (10*N)) :
    ∃ t ∈ Icc 0 H, t ∈ Icc (H/4-2) (3*H/4+2) ∧ P t i = meshCenter N j := by
  obtain ⟨_,_,e⟩ := g.cell j
  obtain ⟨_,_,_,q,_,_⟩ := e.assignments i hi hi'
  have hz : z i ∈ Icc (-1:ℝ) 3 := ⟨e.schedule.range_lower i hi,e.schedule.range_bound i hi⟩
  obtain ⟨t,⟨ht,he⟩,_⟩ := q.flight.unique e.horizon hz e.centre
  have hs := q.flight.secants (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  refine ⟨t,ht,⟨?_,?_⟩,he⟩
  · linarith only [hs.2.2,q.flight.start,hz.1,e.centre.2,he,e.horizon]
  · linarith only [hs.2.1,q.flight.start,hz.2,e.centre.1,he,e.horizon]

/-- Compatibility of label indices with the actual designated trajectories.
An abstract CellRun alone need not use the same target label. -/
def Routed (F : MeshRun (Fin L) κ ν N n H) (J : Finset (Fin L)) (S : Finset κ)
    (n' : ℕ) (P : ℝ → ℕ → ℝ) :=
  (∀ l ∉ J, ∃ i : ℕ, 1 ≤ i ∧ i ≤ n' ∧ ∃ j : Fin (10*N), ∀ t ∈ Icc 0 H,
    P t i = meshCenter N j → F.a.X l t = meshCenter N j) ∧
  (∀ d ∈ S, ∃ i : ℕ, 1 ≤ i ∧ i ≤ n' ∧ ∀ t ∈ Icc 0 H, F.d.X d t = P t i)

omit [Fintype κ] [Fintype ν] in
theorem routed_middle
    (g : AssignedGrid γ F H₀ φ r y n' z P W b σ C K a h c₀ G)
    (h : Routed F J S n' P) :
    (∀ l ∉ J, Middle H (F.a.X l)) ∧ (∀ i ∈ S, Middle H (F.d.X i)) := by
  have key (j : Fin (10*N)) : meshCenter N j ∈ Icc (-2:ℝ) 3 := by
    have h := meshCenter_mem g.mesh j
    constructor <;> linarith [h.1,h.2]
  constructor
  · intro l hl
    obtain ⟨i,hi,hi',j,hit⟩ := h.1 l hl
    obtain ⟨t,ht,hm,he⟩ := cell_meets g i hi hi' j
    exact ⟨t,hm,by rw [hit t ht he]; exact key j⟩
  intro d hd
  obtain ⟨i,hi,hi',he⟩ := h.2 d hd
  have := g.mesh
  let j : Fin (10*N) := ⟨0,by omega⟩
  obtain ⟨t,ht,hm,ht'⟩ := cell_meets g i hi hi' j
  exact ⟨t,hm,by rw [he t ht,ht']; exact key j⟩

theorem joint_gas {C : ℝ} (hg : 1 < γ) (hh : 0 < H) (hc : IsCutProfile H₀)
    (hC : 0 < C) :
    ∃ ε L B K a : ℝ, 0 < ε ∧ 0 < L ∧ 0 < B ∧ 0 < K ∧ 0 < a ∧
    ∀ {κ ν E : Type} [Fintype κ] [Fintype ν] [NormedAddCommGroup E] {N k n d m p : ℕ}
      {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
      {S : Finset κ} {y : ν → ℝ} {J : Finset (Fin d)} {M : Schedule H k S J}
      {φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
      {b σ h c₀ c G R : ℝ} {D : Fin d → κ → ℝ} {u : Fin (m+1) → E},
    0 < m → 0 < p → ∀ hsize : k = (m+1)*p,
    b ≤ ε → σ ≤ 1 → Fixed γ (4*b) F H₀ φ r S y J M D →
    F.Observables γ → bandsMass F.a F.d F.k H ≤ 8*b →
    (∀ s ∈ Ico 0 H, ∀ l, F.v s (la l) ∈ Icc (1/2:ℝ) (3/2)) →
    (∀ s ∈ Ico 0 H, ∀ i, F.v s (ld i) ∈ Icc (-3/2:ℝ) (-1/2)) →
    AssignedGrid γ F H₀ φ r y N z P W b σ C K a h c₀ G →
    Routed F J S N P →
    (1+C)*σ*(amountCoeff γ h c₀ G)⁻¹ ≤ 1 →
    (∀ i : Fin (10*(m+1)*p), meshWeights p c b (meanJumps u) i ≤ W
      (i.cast (by rw [hsize,Nat.mul_assoc]))) →
    (∑ i, F.k.m (r i) H) ≤ R*b^6 →
    SliceEq 1 (F.U 0) (const (reference γ)) ∧
    TransportTrial γ H (4*b) L (B*(4*b)) (reverseError (meshWidth 0 k) N 0)
      (reference γ) F.U ∧
    ∃ (Z : ℝ → ℝ) (q v : ℝ), SliceEq 1 (F.U H) (fun x => gasState γ q v (Z x)) ∧
      Differentiable ℝ Z ∧ Antitone Z ∧ eVariationOn Z univ ≤ ENNReal.ofReal (R*b^6) ∧
      ∀ i : Fin (10*(m+1)*p), ∀ x ∈ meshCell m p i.val, x ∈ Ioo (0:ℝ) 1 →
        meshWeights p c b (meanJumps u) i / meshWidth m p ≤ -deriv Z x := by
  obtain ⟨ρ,δ,L,B,K,a,hρ,hδ,hL,hB,hK,ha,htr⟩ := transport_fixed hg hh hc hC
  obtain ⟨ε,c₁,T,cal⟩ := calibration hg
    (show 0 < stateMatrix γ (reference γ) 0 0 from Real.exp_pos _)
  obtain ⟨η,hη,hu⟩ := uniform_columns hg (show reference γ 1 = 0 from rfl) hh.le
  let W := min η (ε/2)
  have hε := cal.2.1
  have hW : 0 < W := by unfold W; positivity
  refine ⟨min (min (ρ/8) (δ/4)) (min (W/4) 1),L,B,K,a,by positivity,hL,hB,hK,ha,?_⟩
  intro κ ν E _ _ _ N k n d m p F r S y J M φ z P W' b σ h c₀ c G R D u
    hm hp hsize hb hσ f ho hbnd hv hi e hroute hsmall hbase hcontact
  obtain ⟨hta,htd⟩ := routed_middle e hroute
  simp only [le_min_iff] at hb
  have hb₀ := e.budget.strength
  have hv₀ : 4*b ∈ Ioc (0:ℝ) δ := ⟨by positivity,by linarith [hb.1.2]⟩
  have hs : σ*b^3 ≤ 1 := (mul_le_of_le_one_left (by positivity) hσ).trans
    (pow_le_one₀ hb₀.le hb.2.2)
  have htr' := htr (4*b) hv₀ hs f ho
    (hbnd.trans (by linarith only [hb.1.1])) hv hi e
  have hw : UniformColumns γ H W (reference γ) := hu W ⟨hW.le,min_le_left _ _⟩
  have hd : 2*W ≤ ε := by linarith [show W ≤ ε/2 from min_le_right _ _]
  have hu' := (f.update hg hh.le hc cal ho hW hw hd
    (hbnd.trans (by linarith only [hb.2.1])) hv hi).table hc hh.le
  have hk : 2 ≤ k := by rw [hsize]; nlinarith
  obtain ⟨_,_,row⟩ := e.cell ⟨0,by omega⟩
  obtain ⟨h₀,h₁⟩ := middle_clear (by linarith only [row.horizon]) hc hu' hta htd
  obtain ⟨hinit,hend⟩ := f.gas_traces e hg hh.le hm hk hsize h₀ h₁ hsmall hbase hcontact
  exact ⟨hinit,htr',hend⟩



end RateMap
end Glass.Reverse12.Weighted

