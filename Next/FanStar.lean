import Next.WaveJacobian
import Next.StarContact

open Real
namespace Glass

/-- The scalar star equation realizes the outgoing fan in spatial order. -/
theorem fanEnd_star {γ q v S r w T Q : ℝ} (hg : 1 < γ)
    (h : starContact γ q v S r w T Q) :
    fanEnd γ (q,v,S) (q-Q,starJump γ q S r T Q,r-Q) = (r,w,T) := by
  rw [fanEnd,spaceWave_right_iff hg]
  have he := (starContact_iff hg).mp h
  unfold matchPressure at he
  simp [spaceWave,waveState,starJump,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] at he ⊢
  congr 1
  linarith only [he]

end Glass

