import Paper.Sections.MassEvolution
import Paper.Sections.LeftEvolution
import Paper.Sections.RightEvolution
import Paper.Sections.FixedEvolution
import Paper.Sections.SameFamily

/-! §7.3. The three label families share one spatial matrix equation. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]


def runR (F : MeshRun (Fin L) κ ν N n H) (t x : ℝ) :=
  mixR (fun e => bandsQ F.a F.d F.k t e x) (F.R t)

def runPhi (F : MeshRun (Fin L) κ ν N n H) :=
  trialPhi (bandsQ F.a F.d F.k) F.v F.R

def CenterFlow (F : MeshRun (Fin L) κ ν N n H) (t : ℝ) : Prop :=
  (∀ i, HasDerivAt (F.a.X i) (F.v t (la i)) t) ∧
  (∀ i, HasDerivAt (F.d.X i) (F.v t (ld i)) t)

variable {H₀ φ : ℝ → ℝ} {S : Finset κ} {F : MeshRun (Fin L) κ ν N n H}
    {y : ν → ℝ} {J : Finset (Fin L)} {O : Finset κ} {p : State} {t : ℝ}

theorem field_evolution (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hb : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hp : MeshPlan F.a F.d F.k F.P y J O φ (meshWidth 0 N))
    (hr : MeshGenerators γ F H₀ S) (ht : t ∈ Ioo 0 H)
    (hm : MassFlow F t) (hv : CenterFlow F t) (x : ℝ) :
    DifferentiableAt ℝ (fun s => runR F s x) t ∧ DifferentiableAt ℝ (runPhi F t) x ∧
    matrixTime (runR F) t x + matrixSpace (runPhi F) t x =
      (∑ e, spaceRate F.P e t • baseDensity γ F H₀ S t e x) +
      ∑ l, F.a.labelDensity t x l • cutSlope γ F.a H₀ (meshWidth 0 N) t l := by
  have hd := (leafShape_smooth hp.kernel ((meshWidth 0 N)^5)).differentiable (by simp)
  obtain ⟨ha,ha',ea⟩ := left_evolution (F := F) hg hc ht hm.1 hv.1
    (fun i => (hp.left i).2.symm ▸ hd) hr.left S x
  obtain ⟨hd,hd',ed⟩ := right_evolution (F := F) hg ht hm.2.1 hv.2
    (fun i => (hp.right i).2.symm ▸ hd) hr.right H₀ x
  obtain ⟨hk,hk',ek⟩ := fixed_evolution (F := F) ht hm.2.2 hb hp H₀ S x
  have hR := (ha.hasDerivAt.add hd.hasDerivAt).add hk.hasDerivAt
  have hΦ := (ha'.hasDerivAt.add hd'.hasDerivAt).add hk'.hasDerivAt
  unfold matrixTime matrixSpace
  rw [show runPhi F t = fun y => mixPhi (fun e => bandsQ F.a F.d F.k t e y) (F.v t) (F.R t)
    from rfl]
  simp only [runR,mixR,mixPhi,Fintype.sum_sum_type]
  refine ⟨hR.differentiableAt,hΦ.differentiableAt,?_⟩
  refine (congrArg₂ (· + ·) hR.deriv hΦ.deriv).trans ?_
  rw [add_add_add_comm]
  conv_lhs => lhs; rw [add_add_add_comm]
  simp only [la,ld,lk] at ea ed ek ⊢
  rw [ea,ed,ek]
  abel

end Glass
