import Paper.Sections.SortedMotion
import Paper.Sections.BandBalanceODE

/-! §8.4. Coordinates for the finite evolution. Stationary centres are
prescribed by the mesh. The scalar coordinates include signed balances
for every label, before taking positive parts. -/
noncomputable section
open scoped Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology

abbrev State (ι κ ν : Type) :=
  ((ι → ℝ) × (κ → ℝ)) × ((Labels ι κ ν → ℝ) × GasMatrix)

variable {ι κ ν : Type}

def aCenterCLM (i : ι) : State ι κ ν →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)).comp (ContinuousLinearMap.fst ℝ _ _))

def dCenterCLM (i : κ) : State ι κ ν →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)).comp (ContinuousLinearMap.fst ℝ _ _))

def balanceCLM (l : Labels ι κ ν) : State ι κ ν →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) l).comp
    ((ContinuousLinearMap.fst ℝ (Labels ι κ ν → ℝ) GasMatrix).comp
      (ContinuousLinearMap.snd ℝ _ _))

@[simp] theorem aCenterCLM_apply (i : ι) (u : State ι κ ν) :
    aCenterCLM i u = u.1.1 i := rfl

@[simp] theorem dCenterCLM_apply (i : κ) (u : State ι κ ν) :
    dCenterCLM i u = u.1.2 i := rfl

@[simp] theorem balanceCLM_apply (l : Labels ι κ ν) (u : State ι κ ν) :
    balanceCLM l u = u.2.1 l := rfl

variable {S : Finset κ}

def Y (r : Fin (Fintype.card S) ≃ ↥S) (u : State ι κ ν) : Fin (Fintype.card S) → ℝ :=
  fun i => dCenterCLM (r i).val u

@[simp] theorem Y_apply (r : Fin (Fintype.card S) ≃ ↥S) (u : State ι κ ν)
    (i : Fin (Fintype.card S)) : Y r u i = u.1.2 (r i).val := rfl

theorem continuous_Y (r : Fin (Fintype.card S) ≃ ↥S) :
    Continuous (Y (ι := ι) (ν := ν) r) :=
  continuous_pi fun i => (dCenterCLM (r i).val).continuous

end Glass.LeafTable
