import Paper.Sections.BookTrial

/-! §8.2. Control on an initial time interval from the balances and the
spatial integrability of the rates at almost every time. -/

open MeasureTheory Filter Set
namespace Glass.BookRows

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem prefix_total (ht : BookRows a d k P h B)
    (ba : a.Balances (spaceRate P ∘ la)) (bd : d.Balances (spaceRate P ∘ ld))
    (bk : k.Balances (spaceRate P ∘ lk))
    (hi : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ n, Integrable (fun x => (P s x).rate n))
    (hV : 0 < V) (hh : 0 < h) (hB : 0 ≤ B) (hs : 24*spendCoeff h B*V < 1)
    (h₀ : a.total 0 + d.total 0 + k.total 0 ≤ V) :
    ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ V + 24*spendCoeff h B*V^2 := by
  refine TrialBand.trial_mass_of_solved a d k
    (fa := fun l s x => (P s x).rate (la l))
    (fd := fun i s x => (P s x).rate (ld i))
    (fk := fun r s x => (P s x).rate (lk r)) ba bd bk hV hh hB hs h₀ ?_
  intro t hmem _
  apply ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hmem.2)
  filter_upwards [hi,ht] with s hsi hr
  refine ⟨fun l => hsi (la l),fun i => hsi (ld i),fun r => hsi (lk r),?_⟩
  filter_upwards [hr] with x hx
  obtain ⟨_,_,_,_,hrule⟩ := hx
  have he : Sum.elim (Sum.elim (fun l => (P s x).rate (la l)) (fun i => (P s x).rate (ld i)))
      (fun r => (P s x).rate (lk r)) = (P s x).rate := by
    funext n
    rcases n with (l|i)|r <;> rfl
  rw [he]
  exact hrule.costCell

theorem end_bound (ht : BookRows a d k P h B)
    (ba : a.Balances (spaceRate P ∘ la)) (bd : d.Balances (spaceRate P ∘ ld))
    (bk : k.Balances (spaceRate P ∘ lk))
    (hi : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ n, Integrable (fun x => (P s x).rate n))
    (hV : 0 < V) (hh : 0 < h) (hB : 0 ≤ B) (hs : 24*spendCoeff h B*V < 1)
    (h₀ : a.total 0 + d.total 0 + k.total 0 ≤ V) (hH : 0 ≤ H) :
    (∑ i, a.m i H) + (∑ i, d.m i H) + (∑ i, k.m i H) ≤ 2*V := by
  have hmem : H ∈ Icc 0 H := right_mem_Icc.mpr hH
  have hsum {α : Type} [Fintype α] {j : SpeedBand} (F : TrialBand α j H) :
      (∑ i, F.m i H) ≤ F.total H :=
    Finset.sum_le_sum fun i _ => (F.running hmem i).2 H hmem
  refine (add_le_add (add_le_add (hsum a) (hsum d)) (hsum k)).trans ?_
  have he := ht.prefix_total ba bd bk hi hV hh hB hs h₀ H hmem
  linarith only [he,mul_lt_mul_of_pos_right hs hV]

end Glass.BookRows
