import Next.TrialState
import Paper.Sections.LabelChange

/-! §8.4. A change of sorted chart acts by precomposition on the right-moving
centres and their signed balances. It leaves the principal observations fixed. -/
noncomputable section
open scoped Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology

variable {ι κ ν : Type}

/-- Extension of the slot permutation to all three families of labels. -/
def swapLabel (κ ν : Type) (π : Equiv.Perm ι) : Equiv.Perm (Labels ι κ ν) :=
  Equiv.sumCongr (Equiv.sumCongr π (Equiv.refl κ)) (Equiv.refl ν)

theorem swapLabel_fin {L : ℕ} (π : Equiv.Perm (Fin L)) :
    swapLabel κ ν π = sortLabels κ ν π := rfl

@[simp] theorem swapLabel_la (π : Equiv.Perm ι) (i : ι) :
    swapLabel κ ν π (la i) = la (π i) := rfl

@[simp] theorem swapLabel_ld (π : Equiv.Perm ι) (j : κ) :
    swapLabel κ ν π (ld j) = ld j := rfl

@[simp] theorem swapLabel_lk (π : Equiv.Perm ι) (k : ν) :
    swapLabel κ ν π (lk k) = lk k := rfl

def swapState (π : Equiv.Perm ι) : State ι κ ν →L[ℝ] State ι κ ν where
  toFun u := ((fun i => u.1.1 (π i), u.1.2), (fun l => u.2.1 (swapLabel κ ν π l), u.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ((continuous_pi fun i => (continuous_apply (π i)).comp continuous_fst.fst).prodMk
    continuous_fst.snd).prodMk ((continuous_pi fun l =>
      (continuous_apply (swapLabel κ ν π l)).comp continuous_snd.fst).prodMk continuous_snd.snd)

@[simp] theorem swapState_a (π : Equiv.Perm ι) (u : State ι κ ν) (i : ι) :
    (swapState π u).1.1 i = u.1.1 (π i) := rfl

@[simp] theorem swapState_d (π : Equiv.Perm ι) (u : State ι κ ν) :
    (swapState π u).1.2 = u.1.2 := rfl

@[simp] theorem swapState_balance (π : Equiv.Perm ι) (u : State ι κ ν) (l : Labels ι κ ν) :
    (swapState π u).2.1 l = u.2.1 (swapLabel κ ν π l) := rfl

@[simp] theorem swapState_la (π : Equiv.Perm ι) (u : State ι κ ν) (i : ι) :
    (swapState π u).2.1 (la i) = u.2.1 (la (π i)) := rfl

@[simp] theorem swapState_ld (π : Equiv.Perm ι) (u : State ι κ ν) (j : κ) :
    (swapState π u).2.1 (ld j) = u.2.1 (ld j) := rfl

@[simp] theorem swapState_lk (π : Equiv.Perm ι) (u : State ι κ ν) (k : ν) :
    (swapState π u).2.1 (lk k) = u.2.1 (lk k) := rfl

@[simp] theorem swapState_mean (π : Equiv.Perm ι) (u : State ι κ ν) :
    (swapState π u).2.2 = u.2.2 := rfl

@[simp] theorem Y_swapState {S : Finset κ} (r : Fin (Fintype.card S) ≃ ↥S)
    (π : Equiv.Perm ι) (u : State ι κ ν) : Y r (swapState π u) = Y r u := rfl

@[simp] theorem swapState_symm_apply (π : Equiv.Perm ι) (u : State ι κ ν) :
    swapState π.symm (swapState π u) = u := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (Prod.ext (funext fun l => ?_) rfl)
  · exact congrArg u.1.1 (π.apply_symm_apply i)
  · exact congrArg u.2.1 ((swapLabel κ ν π).apply_symm_apply l)

@[simp] theorem swapState_apply_symm (π : Equiv.Perm ι) (u : State ι κ ν) :
    swapState π (swapState π.symm u) = u :=
  swapState_symm_apply π.symm u

theorem continuous_swapState (π : Equiv.Perm ι) :
    Continuous (swapState (κ := κ) (ν := ν) π) :=
  (swapState π).continuous

variable [Fintype ι] [Fintype κ] [Fintype ν]
  {u : ℝ → State ι κ ν} {v : State ι κ ν} {t : ℝ}

theorem swapState_hasDerivAt (π : Equiv.Perm ι) (h : HasDerivAt u v t) :
    HasDerivAt (fun s => swapState π (u s)) (swapState π v) t :=
  (swapState (κ := κ) (ν := ν) π).hasFDerivAt.comp_hasDerivAt t h

theorem aCenter_hasDerivAt (i : ι) (h : HasDerivAt u v t) :
    HasDerivAt (fun s => (u s).1.1 i) (v.1.1 i) t :=
  (aCenterCLM (κ := κ) (ν := ν) i).hasFDerivAt.comp_hasDerivAt t h

theorem dCenter_hasDerivAt (j : κ) (h : HasDerivAt u v t) :
    HasDerivAt (fun s => (u s).1.2 j) (v.1.2 j) t :=
  (dCenterCLM (ι := ι) (ν := ν) j).hasFDerivAt.comp_hasDerivAt t h

theorem balance_hasDerivAt (l : Labels ι κ ν) (h : HasDerivAt u v t) :
    HasDerivAt (fun s => (u s).2.1 l) (v.2.1 l) t :=
  (balanceCLM l).hasFDerivAt.comp_hasDerivAt t h

theorem mean_hasDerivAt (h : HasDerivAt u v t) :
    HasDerivAt (fun s => (u s).2.2) v.2.2 t :=
  h.snd.snd

end Glass.LeafTable
