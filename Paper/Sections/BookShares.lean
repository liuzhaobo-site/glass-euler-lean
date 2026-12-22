import Paper.Sections.CrossingBook

/-! §8. Pointwise shares and signs for all active and omitted rows.
The h margin follows from the certified row whenever a nonzero entry occurs. -/
open scoped Classical
namespace Glass
variable {h A B σ q p D f y : ℝ} {L O I S T : GasMatrix}

theorem RowSolved.h_pos (hs : RowSolved h A B σ q p D L O I S T) : 0 < h := by
  obtain ⟨_,_,_,_,_,_,_,halloc⟩ := hs
  have hw := (atom_full ()).law
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_⟩ := halloc hw hw hw hw
  exact hn.pos

theorem SolvedEntry.signed (he : SolvedEntry h B σ q p D f y L O I S T)
    (hσ : σ = 1 ∨ σ = -1) (hq : 0 ≤ q) (hp : 0 ≤ p) : 0 ≤ σ*f := by
  rcases he with ⟨rfl,_,_⟩ | ⟨A,hA,hs,hf⟩
  · simp
  · exact (hs.coefficients hf hs.h_pos hA hq hp hσ).1

theorem SolvedEntry.share (he : SolvedEntry h B σ q p D f y L O I S T)
    (hσ : σ = 1 ∨ σ = -1) (hq : 0 ≤ q) (hp : 0 ≤ p)
    {u v g : ℝ} (heq : q*p = u*v) (hg : g = f ∨ g = -f) : AcousticShare h B u v g := by
  rcases he with ⟨rfl,_,_⟩ | ⟨A,hA,hs,hf⟩
  · exact Or.inl (by simpa using hg)
  · exact Or.inr ⟨A,σ,q,p,D,f,y,L,O,I,S,T,hA,hσ,hq,hp,heq,hs,hf,hg⟩

namespace CrossingBook
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {P : CrossingBook ι κ ν} {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ}
    {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}

theorem Rules.gainShare (hr : P.Rules h B a d k M Tad Tak Tkd)
    (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r) (l : ι) :
    (∀ i, AcousticShare h B (a l) (d i) (P.ad l i)) ∧
      ∀ r, AcousticShare h B (a l) (k r) (P.ak l r) :=
  ⟨fun i => (hr.ad l i).share (Or.inl rfl) (ha l) (hd i) rfl (Or.inl rfl),
    fun r => (hr.ak l r).share (Or.inl rfl) (ha l) (hk r) rfl (Or.inl rfl)⟩

theorem Rules.inputShare (hr : P.Rules h B a d k M Tad Tak Tkd)
    (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r) (i : κ) :
    (∀ l, AcousticShare h B (d i) (a l) (-(P.D l i * P.ad l i))) ∧
      ∀ r, AcousticShare h B (d i) (k r) (P.kd r i) := by
  constructor
  · intro l
    rcases hr.flag l i with hD | hD
    · exact Or.inl (by simp [hD])
    · rw [hD,one_mul]
      exact (hr.ad l i).share (Or.inl rfl) (ha l) (hd i) (mul_comm _ _) (Or.inr rfl)
  · exact fun r => (hr.kd r i).share (Or.inr rfl) (hk r) (hd i) (mul_comm _ _) (Or.inl rfl)

theorem Rules.charge_nonneg (hr : P.Rules h B a d k M Tad Tak Tkd)
    (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r) (l : ι) : 0 ≤ P.charge l := by
  unfold charge
  refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun i _ => ?_
  split
  · simpa using (hr.kd r i).signed (Or.inr rfl) (hk r) (hd i)
  · exact le_rfl

theorem Rules.birth_nonneg (hr : P.Rules h B a d k M Tad Tak Tkd)
    (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r) (i : κ) :
    0 ≤ P.birth i := by
  apply mul_nonneg (hr.weight.1 i)
  refine add_nonneg (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => ?_)
    (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun r _ => ?_)
  · apply mul_nonneg
    · rcases hr.flag l j with he|he <;> norm_num [he]
    · simpa using (hr.ad l j).signed (Or.inl rfl) (ha l) (hd j)
  · simpa using (hr.ak l r).signed (Or.inl rfl) (ha l) (hk r)

omit [Fintype ι] in
theorem charge_zero (P : CrossingBook ι κ ν) (l : ι) (hl : ∀ r, P.payer r ≠ l) :
    P.charge l = 0 := by simp [charge,hl]

theorem birth_zero (P : CrossingBook ι κ ν) (i : κ) (hi : P.w i = 0) :
    P.birth i = 0 := by simp [birth,hi]

end CrossingBook
end Glass
