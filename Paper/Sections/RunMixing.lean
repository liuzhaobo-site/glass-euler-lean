import Paper.Sections.InactiveProjection
import Paper.Sections.Mixing

/-! §9.3. The three oriented families appearing in the local book
give exactly the negative spatial bracket contribution. -/
noncomputable section
open Set
namespace Glass

variable {ι κ ν : Type}

private def mixRank : Labels ι κ ν → Fin 3 :=
  Sum.elim (Sum.elim (fun _ => 0) (fun _ => 2)) (fun _ => 1)

private theorem mixRank_sum [Fintype ι] [Fintype κ] [Fintype ν]
    (B : Labels ι κ ν → Labels ι κ ν → GasMatrix) :
    (∑ e, ∑ f, if mixRank e < mixRank f then B e f else 0) =
      (∑ l, ∑ i, B (la l) (ld i)) + (∑ l, ∑ k, B (la l) (lk k)) +
      (∑ k, ∑ i, B (lk k) (ld i)) := by
  simp [Labels,Fintype.sum_sum_type,la,ld,lk,mixRank,Finset.sum_add_distrib,
    show (0:Fin 3) < 2 by decide,show (1:Fin 3) < 2 by decide]
  exact add_right_comm _ _ _

variable [Fintype κ] [Fintype ν] {L N n : ℕ} {γ H t c b : ℝ}
    {F : MeshRun (Fin L) κ ν N n H} {p : State}

/-- The equal-family assumption is local to the point where both
densities are nonzero. Stationary labels already have equal speed. -/
theorem run_mixing (hv : F.Valid γ p c b) (ht : t ∈ Icc 0 H) (x : ℝ)
    (ha : ∀ l j, F.a.labelDensity t x l * F.a.labelDensity t x j ≠ 0 →
      F.v t (la l) = F.v t (la j) ∨ F.R t (la l) = F.R t (la j))
    (hd : ∀ i j, F.d.labelDensity t x i * F.d.labelDensity t x j ≠ 0 →
      F.v t (ld i) = F.v t (ld j) ∨ F.R t (ld i) = F.R t (ld j)) :
    let Z := stateMatrix γ (F.U t x)
    let q := fun e => bandsQ F.a F.d F.k t e x
    Z * gasBracket (mixR q (F.R t)) (mixPhi q (F.v t) (F.R t)) * Z⁻¹ =
      -runMixSum γ F t x := by
  intro Z q
  have hr (e : Labels (Fin L) κ ν) : ∃ r v s, F.R t e = triLie r v s := by
    rcases e with (l|i)|k
    · exact ⟨_,_,_,(hv.motion.left t ht l).2⟩
    · exact ⟨_,_,_,(hv.motion.right t ht i).2⟩
    · exact ⟨_,_,_,(hv.motion.fixed t ht k).1⟩
  have hsame (e f : Labels (Fin L) κ ν) (he : mixRank e = mixRank f) :
      q e * q f = 0 ∨ F.v t e = F.v t f ∨ F.R t e = F.R t f := by
    rcases e with (l|i)|k <;> rcases f with (j|u)|r <;>
      simp [mixRank] at he
    · exact or_iff_not_imp_left.mpr (ha l j)
    · exact or_iff_not_imp_left.mpr (hd i u)
    · exact Or.inr (Or.inl ((hv.motion.fixed t ht k).2.trans (hv.motion.fixed t ht r).2.symm))
  have h := mixing (gasMatrix_isUnit γ (Real.log (pressure γ (F.U t x)))
    (F.U t x 1) (entropy γ (F.U t x))) mixRank q (F.v t) (F.R t) hr hsame
  rw [mixRank_sum] at h
  exact h

end Glass
