import Next.BranchMass
import Next.BranchTie
import Paper.Sections.SortCohesion

/-! §§7–8. Use the integrated scalar coordinates to compare two sorting regions. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

variable {ρ : Order H N n} {B : MatrixField c b ρ}
    {v : Branch c b ρ → ℝ → EState H N n}

def IntertwinesAlong (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (A : MatrixField c b σ) (B : MatrixField c b ρ)
    (p : Branch c b σ) (q : Branch c b ρ) (z : ℝ → EState H N n) : Prop :=
  ∀ j, ∀ᵐ s ∂volume.restrict (Icc (launchTime j) (launchEnd j)),
    let y := z (launchTime j)
    let w := z s
    sampled H₀ hw B j q (swapState (relabel σ ρ) y) s (swapState (relabel σ ρ) w) =
      swapState (relabel σ ρ) (sampled H₀ hw A j p y s w)

theorem Solves.tie_along (hu : Solves γ H₀ hw A u) (hv : Solves γ H₀ hw B v)
    (hH : 0 ≤ H) {x : Domain H c b N n} {h : x ∈ chamber σ} {k : x ∈ chamber ρ}
    (he : IntertwinesAlong H₀ hw A B ⟨x,h⟩ ⟨x,k⟩ (u ⟨x,h⟩)) :
    EqOn (v ⟨x,k⟩) (fun t => swapState (relabel σ ρ) (u ⟨x,h⟩ t)) (Icc 0 H) := by
  let perm := relabel σ ρ
  apply hv.unique
  · rw [hu.initial]
    exact initial_relabel γ x h k
  · exact (swapState (κ := TrialLabels H N n) (ν := Fin (10*N)) perm).lipschitzWith
      |>.comp_absolutelyContinuousOnInterval (hu.ac hH ⟨x,h⟩)
  intro j
  unfold OnStep
  filter_upwards [hu.step j ⟨x,h⟩,he j] with s hs hs'
  dsimp only at hs'
  rw [hs']
  exact swapState_hasDerivAt perm hs

theorem Solves.signed (h : Solves γ H₀ hw A u) (hH : 0 ≤ H) (hb : 0 ≤ b)
    {p : Branch c b σ} {F : FieldRun H N n}
    (hs : ReadsState F (u p))
    (hr : ReadsRate F (actualRate hw.1 (sampled H₀ hw A) p (u p))) :
    ∀ i, F.a.signedMass (spaceRate F.P ∘ la) i H = (u p H).2.1 (la i) :=
  fun i => (TrialBand.balances_of_ode F.a hH (fun l => balanceCLM (la l))
    (h.ac hH p) (h.derivatives p) (r := spaceRate F.P ∘ la)
    (fun l => hr (la l)) (fun l => h.positive hb p (la l)) hs.ma).2 i H
    (right_mem_Icc.mpr hH)

theorem tie_read {F G : FieldRun H N n} {p q : ℝ → EState H N n}
    (hs : ReadsState F p) (ht : ReadsState G q)
    (he : EqOn q (fun t => swapState (relabel σ ρ) (p t)) (Icc 0 H)) :
    (∀ l, EqOn (F.a.X (σ.symm l)) (G.a.X (ρ.symm l)) (Icc 0 H)) ∧
    (∀ l, EqOn (F.a.m (σ.symm l)) (G.a.m (ρ.symm l)) (Icc 0 H)) ∧
    (∀ i, EqOn (F.d.X i) (G.d.X i) (Icc 0 H)) := by
  refine ⟨?_,?_,?_⟩
  · intro l t h
    rw [hs.xa _ _ h,ht.xa _ _ h,he h]
    simp only [aCenterCLM_apply,swapState_a,relabel,Equiv.trans_apply,Equiv.apply_symm_apply]
  · intro l t h
    rw [hs.ma _ _ h,ht.ma _ _ h,he h]
    simp only [balanceCLM_apply,swapState_la,relabel,Equiv.trans_apply,Equiv.apply_symm_apply]
  · intro i t h
    rw [hs.xd _ _ h,ht.xd _ _ h,he h]
    rfl

theorem Solves.same_data {φ : ℝ → ℝ} {x : Domain H c b N n}
    {h : x ∈ chamber σ} {k : x ∈ chamber ρ}
    {τ υ : Fin (count H N n) → ℝ} {F G : FieldRun H N n}
    (hu : Solves γ H₀ hw A u) (hv : Solves γ H₀ hw B v)
    (hc : IsCutProfile H₀) (h₀ : 0 ≤ H) (hb : 0 ≤ b)
    (hH : H * √(meshWidth 0 N) ≤ 1/2)
    (hf : Raw γ (TrialLabels.embed H N n) σ F (⟨x,h⟩ : Branch c b σ))
    (hg : Raw γ (TrialLabels.embed H N n) ρ G (⟨x,k⟩ : Branch c b ρ))
    (hs : ReadsState F (u ⟨x,h⟩)) (ht : ReadsState G (v ⟨x,k⟩))
    (hr : ReadsRate F (actualRate hw.1 (sampled H₀ hw A) ⟨x,h⟩ (u ⟨x,h⟩)))
    (hr' : ReadsRate G (actualRate hw.1 (sampled H₀ hw B) ⟨x,k⟩ (v ⟨x,k⟩)))
    (he : IntertwinesAlong H₀ hw A B ⟨x,h⟩ ⟨x,k⟩ (u ⟨x,h⟩)) (hp : F.U = G.U) :
    SameData (TrialLabels.embed H N n) σ ρ
      (finish H₀ φ (TrialLabels.embed H N n) σ F (⟨x,h⟩ : Branch c b σ) τ)
      (finish H₀ φ (TrialLabels.embed H N n) ρ G (⟨x,k⟩ : Branch c b ρ) υ) := by
  have hq := hu.tie_along hv h₀ he
  obtain ⟨ha,hm,hd⟩ := tie_read hs ht hq
  refine ⟨hp,ha,fun a => hd _,fun l _ => hm l (left_mem_Icc.mpr h₀),?_,
    costTable_eq hc hw hH hf hg ha hm (fun a => hd _)⟩
  intro l _
  change F.a.signedMass (spaceRate F.P ∘ la) (σ.symm l) H =
    G.a.signedMass (spaceRate G.P ∘ la) (ρ.symm l) H
  rw [hu.signed h₀ hb hs hr,hv.signed h₀ hb ht hr',hq (right_mem_Icc.mpr h₀)]
  simp only [swapState_la,relabel,Equiv.trans_apply,Equiv.apply_symm_apply]

end Glass.LeafTable
