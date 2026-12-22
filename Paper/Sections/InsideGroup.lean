import Paper.Sections.EntrySquare
import Paper.Sections.GroupAD

/-! §9.1, after (9.3). The current positive-weight group is contained
in one first-entry class. Its mass controls the first term of (7.7). -/
open Set Real
namespace Glass

variable {H t w : ℝ} {L : ℕ} {H₀ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {σ : Type} [Fintype σ] [Nonempty σ] {D : σ → ℝ → ℝ} {j : ℕ} {l : Fin L}

theorem inside_group_entry {inside : Fin L → ℝ → Prop}
    (he : EntrySystem H (groupWeight H₀ w (fun i => a.X i 0)) inside)
    (hm : ∀ i s t, s ∈ Icc 0 H → t ∈ Icc 0 H → s ≤ t → a.m i t ≤ 2*a.m i s)
    (ht : t ∈ Icc 0 H)
    (hi : Entered (groupWeight H₀ w (fun i => a.X i 0)) inside l t) :
    let p := groupWeight H₀ w (fun i => a.X i 0)
    let g := entryClass H p inside
    activeMass (p t) (fun i => a.m i t) l ≤ 2 * entryMass g (entryLeaf a H₀ w inside) (g l) := by
  intro p g
  unfold activeMass entryMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : 0 < p t l i
  · have hg : g i = g l := (he.contributing_pair ht hi hp).1.symm
    rw [ite_eq_left hp,ite_eq_left hg]
    exact entryLeaf_bound he hm ht (he.entered_same ht hi hp)
  · rw [ite_eq_right hp]
    apply mul_nonneg (by norm_num)
    split
    · exact entryLeaf_nonneg he i
    · exact le_rfl

theorem inside_group
    (he : EntrySystem H (groupWeight H₀ w (fun i => a.X i 0)) (waveInside D H j a.X))
    (hm : ∀ i s t, s ∈ Icc 0 H → t ∈ Icc 0 H → s ≤ t → a.m i t ≤ 2*a.m i s)
    (ht : t ∈ Icc 0 H)
    (hi : Entered (groupWeight H₀ w (fun i => a.X i 0)) (waveInside D H j a.X) l t) :
    activeMass (groupWeight H₀ w (fun i => a.X i 0) t) (fun i => a.m i t) l ≤
      2 * √(entrySquare D a H₀ w j) := by
  let g := entryClass H (groupWeight H₀ w (fun i => a.X i 0)) (waveInside D H j a.X)
  let m := entryLeaf a H₀ w (waveInside D H j a.X)
  refine (inside_group_entry he hm ht hi).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.trans_le
    (sqrt_le_sqrt (Finset.single_le_sum (f := fun u => (entryMass g m u)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (g l)))))

theorem inside_group_sq
    (he : EntrySystem H (groupWeight H₀ w (fun i => a.X i 0)) (waveInside D H j a.X))
    (hm : ∀ i s t, s ∈ Icc 0 H → t ∈ Icc 0 H → s ≤ t → a.m i t ≤ 2*a.m i s)
    (ht : t ∈ Icc 0 H)
    (hi : Entered (groupWeight H₀ w (fun i => a.X i 0)) (waveInside D H j a.X) l t) :
    (activeMass (groupWeight H₀ w (fun i => a.X i 0) t) (fun i => a.m i t) l)^2 ≤
      4 * entrySquare D a H₀ w j := by
  have hpos : 0 ≤ activeMass (groupWeight H₀ w (fun i => a.X i 0) t) (fun i => a.m i t) l :=
    Finset.sum_nonneg fun i _ => by split; exact a.pos i t ht; exact le_rfl
  have hs : 0 ≤ entrySquare D a H₀ w j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (pow_le_pow_left₀ hpos (inside_group he hm ht hi) 2).trans_eq ?_
  rw [mul_pow,sq_sqrt hs]
  norm_num

section
variable {κ ν : Type} [Fintype κ] [Fintype ν] {γ h δ A B scale V : ℝ} {Z : ℝ → GasMatrix}
    {P : CrossingBook (Fin L) κ ν} {q v Rv : Labels (Fin L) κ ν → ℝ}
    {R M : Labels (Fin L) κ ν → GasMatrix} {U : Fin L → ν → GasMatrix}
    {Tad : Fin L → κ → GasMatrix} {Tak : Fin L → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    {adOn : Fin L → κ → Prop} {akOn : Fin L → ν → Prop} {kdOn : ν → κ → Prop}

/-- The contribution from the a column in the actual allocation row.
The separate designated jump is retained explicitly, also for omitted rows. -/
theorem RowParameters.inside_ad (hrow : RowParameters γ h δ A B)
    (hg : 1 < γ) (hh : 0 < h) (hB : 0 ≤ B)
    (hc : IsCutProfile H₀) (hw : 0 < w)
    (he : EntrySystem H (groupWeight H₀ w (fun i => a.X i 0)) (waveInside D H j a.X))
    (hm : ∀ i s t, s ∈ Icc 0 H → t ∈ Icc 0 H → s ≤ t → a.m i t ≤ 2*a.m i s)
    (ht : t ∈ Icc 0 H)
    (hi : Entered (groupWeight H₀ w (fun i => a.X i 0)) (waveInside D H j a.X) l t)
    (ha : a.total t ≤ 2*V)
    (G : P.Geometry γ h δ scale V Z q Rv R M)
    (E : P.Equations γ scale q v R M U Tad Tak Tkd adOn akOn kdOn)
    (C : P.Columns γ V Z M)
    (hl : ∀ l, M (la l) = principalColumn γ (-1) Z
      (groupWeight H₀ w (fun i => a.X i 0) t) (fun i => a.m i t)
      (fun i x => a.φ i (x-a.X i t)) l)
    (md : κ → ℝ)
    (hd : ∀ i, MassColumn γ V Z (-1) 0 (-1)
      (-deriv (jump γ) (md i)) (-deriv (jump γ) (md i)) (M (ld i))) (i : κ) :
    P.yad l i = (M (la l) 2 2 + P.D l i * deriv (jump γ) (md i)) * P.ad l i ∧
    0 ≤ M (la l) 2 2 * P.ad l i ∧
    M (la l) 2 2 * P.ad l i ≤ 16*shockCoeff γ * entrySquare D a H₀ w j * P.ad l i ∧
    M (la l) 2 2 * P.ad l i ≤
      16*shockCoeff γ * entrySquare D a H₀ w j * (2*B/h * (q (la l) * q (ld i))) := by
  obtain ⟨hy,hlo,hup⟩ := hrow.local_ad hg hc hw a ht ha G E C hl md hd l i
  choose m hcol using C.left
  have hr := (hrow P m md G E C hcol hd).1.ad l i
  have hf : 0 ≤ P.ad l i := by
    simpa only [one_mul] using hr.signed (Or.inl rfl) (G.density _) (G.density _)
  have hf' : P.ad l i ≤ 2*B/h * (q (la l) * q (ld i)) := by
    simpa only [one_mul,Function.comp_apply] using
      (hr.upper_coefficients hh hB (G.density _) (G.density _)).1
  have hγ := shockCoeff_pos hg
  have hs : 0 ≤ entrySquare D a H₀ w j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb := hup.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (inside_group_sq he hm ht hi) (by positivity)) hf)
  rw [show 4*shockCoeff γ*(4*entrySquare D a H₀ w j) =
    16*shockCoeff γ*entrySquare D a H₀ w j by ring] at hb
  exact ⟨hy,hlo,hb,hb.trans (mul_le_mul_of_nonneg_left hf' (by positivity))⟩

end
end Glass
