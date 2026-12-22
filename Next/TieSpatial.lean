import Next.TieBlend
import Next.StateAssembly
import Next.BranchTie

/-! §8.4. The spatial coefficient is independent of the order chosen
among equal initial centres. Only the moving a labels are permuted. -/
noncomputable section
open Set
open scoped NNReal Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {φ : ℝ → ℝ} {v w : ℝ → EState H N n}
    {M M' : ℝ≥0} (γ : ℝ) (H₀ : ℝ → ℝ)
    (hl : LipschitzOnWith M v (Icc 0 H)) (hs : AcousticPaths H N n v)
    (hl' : LipschitzOnWith M' w (Icc 0 H)) (hs' : AcousticPaths H N n w)
    (hφ : IsLeafKernel φ) (hw' : 0 < meshWidth 0 N)
    (P : Allocation H N n) (U : Path) (Q : Allocation H N n) (V : Path)

private theorem right_field_eq {L : ℕ} {κ ν : Type}
    (a a' : TrialBand (Fin L) .a H) (d d' : TrialBand κ .d H)
    (r : ℝ) (S : Finset κ) (t : ℝ) (i : κ) (h : d.m i t = d'.m i t) :
    spatialField (ν := ν) γ a d H₀ r S t (ld i) =
      spatialField (ν := ν) γ a' d' H₀ r S t (ld i) :=
  congrArg (fun m => shockField γ 1 (if i ∈ S then m else 0)) h

set_option maxHeartbeats 600000 in
theorem tie_spatial {x : Domain H c b N n} {σ ρ : Order H N n}
    (h : x ∈ chamber σ) (k : x ∈ chamber ρ)
    (hv : ∀ i, (v 0).1.1 i = x.2.val.1.1 (σ i))
    (hw : ∀ i, (w 0).1.1 i = x.2.val.1.1 (ρ i))
    (he : EqOn w (fun t => swapState (relabel σ ρ) (v t)) (Icc 0 H)) :
    let F := assemble γ H₀ hl hs hφ hw' P U
    let G := assemble γ H₀ hl' hs' hφ hw' Q V
    EqOn (spatialR γ G.a G.d G.k H₀ (meshWidth 0 N) (principalSet H N n))
      (spatialR γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n)) (Icc 0 H) := by
  intro F G t ht
  let π := relabel σ ρ
  let e := sortLabels (TrialLabels H N n) (Fin (10*N)) π
  have ha (i) : G.a.m i t = F.a.m (π i) t :=
    by
      have h' := congrArg (fun y : EState H N n => max (y.2.1 (la i)) 0) (he ht)
      exact h'
  have hd (i) : G.d.m i t = F.d.m i t :=
    by
      have h' := congrArg (fun y : EState H N n => max (y.2.1 (ld i)) 0) (he ht)
      exact h'
  have hr (l : FieldLabel H N n) : G.R t l = F.R t (e l) := by
    rcases l with (i|i)|i
    · have hv' : (fun j => F.a.X j 0) = x.2.val.1.1 ∘ σ := funext hv
      have hw'' : (fun j => G.a.X j 0) = x.2.val.1.1 ∘ ρ := funext hw
      have he' : (fun j => G.a.m j t) = (fun j => F.a.m j t) ∘ π := funext ha
      have hh : blendMass (groupWeight H₀ (meshWidth 0 N) (fun j => G.a.X j 0) t)
          (fun j => G.a.m j t) i =
        blendMass (groupWeight H₀ (meshWidth 0 N) (fun j => F.a.X j 0) t)
          (fun j => F.a.m j t) (π i) := by
        rw [hv',hw'',he']
        exact tie_blend x.2.val.1.1 (fun j => F.a.m j t) σ ρ h k H₀ (meshWidth 0 N) t i
      exact congrArg (shockField γ (-1)) hh
    · exact right_field_eq (ν := Fin (10*N)) γ H₀ G.a F.a G.d F.d (meshWidth 0 N)
        (principalSet H N n) t i (hd i)
    · rfl
  funext y
  have hq (l : FieldLabel H N n) : bandsQ G.a G.d G.k t l y = bandsQ F.a F.d F.k t (e l) y := by
    rcases l with (i|i)|i
    · have hx : G.a.X i t = F.a.X (π i) t :=
        by
          have h' := congrArg (fun z : EState H N n => z.1.1 i) (he ht)
          exact h'
      exact congrArg₂ (fun m z => m * G.a.φ i (y-z)) (ha i) hx
    · have hx : G.d.X i t = F.d.X i t :=
        by
          have h' := congrArg (fun z : EState H N n => z.1.2 i) (he ht)
          exact h'
      exact congrArg₂ (fun m z => m * G.d.φ i (y-z)) (hd i) hx
    · have h' := congrArg (fun z : EState H N n =>
        max (z.2.1 (lk i)) 0 * G.k.φ i (y-meshCenter N i)) (he ht)
      exact h'
  change (∑ l, bandsQ G.a G.d G.k t l y • G.R t l) =
    ∑ l, bandsQ F.a F.d F.k t l y • F.R t l
  refine Eq.trans ?_ (Equiv.sum_comp e (fun l => bandsQ F.a F.d F.k t l y • F.R t l))
  exact Finset.sum_congr rfl fun l _ => congrArg₂ (· • ·) (hq l) (hr l)

end Glass.LeafTable
