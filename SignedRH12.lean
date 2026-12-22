import SignedWave12
import Next.SpaceEntropy
open Real
noncomputable section
namespace Glass.Interaction12

def signedState (γ ε q v S b : ℝ) : State :=
  gasState γ (q+b) (v+ε*(exp q/acousticC γ q S)*signedPsi γ b) (S+jump γ b)

theorem signedState_rh {γ ε : ℝ} (hg : 1 < γ) (he : ε = -1 ∨ ε = 1) (q v S b : ℝ) :
    flux γ (signedState γ ε q v S b)-flux γ (gasState γ q v S) =
      (ε*acousticC γ q S*chi γ b) • (signedState γ ε q v S b-gasState γ q v S) := by
  have h : ε*(exp q/acousticC γ q S)*signedPsi γ b =
      (exp (q+b)-exp q)/(ε*acousticC γ q S*chi γ b) := by
    rw [signedPsi,exp_add]
    rcases he with rfl|rfl <;> simp [div_eq_mul_inv,mul_inv_rev] <;> ring
  rw [signedState,h]
  exact signed_gas_rh hg he q v S b

def signedSpeed (γ : ℝ) (i : Fin 3) (σ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  if i=0 then acousticC γ p.1 p.2.2*(-chi γ (-σ))
  else if i=1 then 0
  else let r := signedWave γ i σ p
       acousticC γ r.1 r.2.2*chi γ (-σ)

theorem signedWave_rh {γ : ℝ} (hg : 1 < γ) (i : Fin 3) (σ : ℝ) (p : ℝ × ℝ × ℝ) :
    flux γ (rowGas γ (signedWave γ i σ p))-flux γ (rowGas γ p) =
      signedSpeed γ i σ p • (rowGas γ (signedWave γ i σ p)-rowGas γ p) := by
  fin_cases i
  · have he : signedState γ (-1) p.1 p.2.1 p.2.2 (-σ) = rowGas γ (signedWave γ 0 σ p) := by
      simp [signedState,signedWave,rowGas,sub_eq_add_neg]
    have h := signedState_rh hg (Or.inl rfl) p.1 p.2.1 p.2.2 (-σ)
    rw [he] at h
    simpa [signedSpeed,rowGas,mul_comm,mul_left_comm,mul_assoc] using h
  · have h : flux γ (rowGas γ (signedWave γ 1 σ p)) = flux γ (rowGas γ p) := by
      simp [signedWave,rowGas,contact_iff hg]
    simp [signedSpeed,h]
  · let r := signedWave γ 2 σ p
    have he : signedState γ 1 r.1 r.2.1 r.2.2 (-σ) = rowGas γ p := by
      simp [signedState,r,signedWave,rowGas]
    have h := signedState_rh hg (Or.inr rfl) r.1 r.2.1 r.2.2 (-σ)
    rw [he,one_mul] at h
    change flux γ (rowGas γ r)-flux γ (rowGas γ p) =
      (acousticC γ r.1 r.2.2*chi γ (-σ)) • (rowGas γ r-rowGas γ p)
    have hn := congrArg Neg.neg h
    simpa only [← smul_neg,neg_sub,rowGas] using hn
end Glass.Interaction12
