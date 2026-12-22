import Next.PrefixCost
import Next.PrefixSpeeds
import Next.CellSource
import Next.BranchMass

/-! Only the moving centres need a Lipschitz estimate on the prefix. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C w : ℝ} {φ H₀ : ℝ → ℝ} {L N : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]

variable {H b c h J V t : ℝ} {n : ℕ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

private def partialBand {α : Type} {j : SpeedBand}
    (u : ℝ → EState H N n) (hu : ContinuousOn u (Icc 0 t)) (tag : α → FieldLabel H N n)
    (X : α → ℝ → ℝ)
    (hs : ∀ i, LipschitzOnWith 2 (X i) (Icc 0 t) ∧ InSpeedBand t j (X i))
    (hφ : IsLeafKernel φ) {r : ℝ} (hr : 0 < r) : TrialBand α j t where
  X := X
  m := fun i t => max ((u t).2.1 (tag i)) 0
  φ := fun _ => leafShape φ r
  A := fun _ => 2
  lip := fun i => (hs i).1
  speed := fun i => (hs i).2
  cont := fun i => continuous_max.comp_continuousOn
    (((balanceCLM (tag i)).continuous.comp_continuousOn hu).prodMk
      (continuousOn_const (c := (0:ℝ))))
  pos := fun _ _ _ => le_max_right _ _
  shape := fun _ => (leafShape_smooth hφ r).continuous
  compact := fun _ => leafShape_compact hφ hr
  nonneg := fun _ => leafShape_nonneg hφ hr
  prob := fun _ => leafShape_integral hφ hr

def AtStateRules (h J : ℝ) (φ : ℝ → ℝ) (v : EState H N n) (x : ℝ)
    (P : CrossingBook (Fin (count H N n)) (TrialLabels H N n) (Fin (10*N))) : Prop :=
  let q := fun i => sliceQ φ (meshWidth 0 N) (meshCenter N) v i x
  ∃ M Tad Tak Tkd, P.Rules h J (q ∘ la) (q ∘ ld) (q ∘ lk) M Tad Tak Tkd

theorem prefix_total_of_rules {M B K D : ℝ} (hr : SpeedRange γ r δ C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hH : 512 ≤ H) (hB : B ≤ δ) (hb : 0 ≤ b)
    {G : CellField c b σ} {p : Branch c b σ} {u : ℝ → EState H N n}
    (ht : t ∈ Icc 0 H) (h₀ : u 0 = initialState γ σ p)
    (ha : AbsolutelyContinuousOnInterval u 0 t)
    (hm : ∀ s ∈ Icc 0 t, u s ∈ massRegion γ M B r H N n)
    (hs : PrefixSteps (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ G))) p u t)
    (hV : 0 < V) (hh : 0 < h) (hJ : 0 ≤ J) (hsmall : 24*spendCoeff h J*V < 1)
    (hstart : positiveTotal (initialState γ σ p).2.1 ≤ V) (hpos : 0 < H) :
    let P := orbitBook hpos H₀ hw G (fun _ => u) p
    (∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i, Integrable (fun x => (P s x).rate i)) →
    (∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x, AtStateRules h J φ (u s) x (P s x)) →
    positiveTotal (u t).2.1 ≤ 2*V := by
  intro P hi he
  have hu : ContinuousOn u (Icc 0 t) := by
    simpa only [uIcc_of_le ht.1] using ha.continuousOn
  obtain ⟨hl,hd⟩ := hr.prefix_speeds hg hc hφ hH hB ht h₀ ha hm hs
  let a := partialBand u hu la (fun i s => (u s).1.1 i) hl hφ (pow_pos hw.1 5)
  let d := partialBand u hu ld (fun i s => (u s).1.2 i) hd hφ (pow_pos hw.1 5)
  let k := partialBand (j := .k) u hu lk (fun i _ => meshCenter N i)
    (fun i => ⟨((LipschitzWith.const _).weaken (by norm_num)).lipschitzOnWith,
      stationary_speed t _⟩) hφ (mul_pos two_pos hw.1)
  have hp : BookRows a d k P h J := he
  have hder := (prefixSteps_iff hw.1 ht.2).mp hs
  have hrate (i : FieldLabel H N n) := ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc_right ht.2)
    (cell_reads_rate hpos hw γ H₀ φ G (fun _ => u) p i)
  have hinit (i : FieldLabel H N n) : 0 ≤ balanceCLM i (u 0) := by
    rw [h₀]
    exact initialState_pos (γ := γ) hb σ p i
  have hsum : a.total 0 + d.total 0 + k.total 0 ≤ V := by
    have h : positiveTotal (u 0).2.1 ≤ V := h₀.symm ▸ hstart
    rw [positiveTotal,Fintype.sum_sum_type,Fintype.sum_sum_type] at h
    simp only [TrialBand.total,runningMass,Icc_self,image_singleton,csSup_singleton]
    exact h
  rw [positiveTotal,Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine hp.end_bound ?_ ?_ ?_ hi hV hh hJ hsmall hsum ht.1
  · exact (a.balances_of_ode ht.1 (fun i => balanceCLM (la i)) ha hder
      (fun i => hrate (la i)) (fun i => hinit (la i)) (fun _ _ _ => rfl)).1
  · exact (d.balances_of_ode ht.1 (fun i => balanceCLM (ld i)) ha hder
      (fun i => hrate (ld i)) (fun i => hinit (ld i)) (fun _ _ _ => rfl)).1
  · exact (k.balances_of_ode ht.1 (fun i => balanceCLM (lk i)) ha hder
      (fun i => hrate (lk i)) (fun i => hinit (lk i)) (fun _ _ _ => rfl)).1

end Glass.LeafTable
