import Paper.Sections.BookCost
import Paper.Sections.BookSplit
import Paper.Sections.BookShares
import Paper.Sections.SignedMass

/-! §8.2. The rates come from the same three finite linear systems. -/
noncomputable section
open MeasureTheory Filter Set
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B : ℝ}
    (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν)

def spaceRate (n : Labels ι κ ν) (s : ℝ) := ∫ x, (P s x).rate n
def debit (H : ℝ) (l : ι) (s : ℝ) :=
  (Icc 0 H).indicator (fun t => ∫ x, (P t x).charge l) s
def credit (H : ℝ) (i : κ) (s : ℝ) :=
  (Icc 0 H).indicator (fun t => ∫ x, (P t x).birth i) s

def BookRows (h B : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    ∃ M Tad Tak Tkd, (P t x).Rules h B (a.labelDensity t x) (d.labelDensity t x)
      (k.labelDensity t x) M Tad Tak Tkd

structure BookTrial (h B : ℝ) : Prop where
  rows : BookRows a d k P h B
  ba : a.Balances (spaceRate P ∘ la)
  bd : d.Balances (spaceRate P ∘ ld)
  bk : k.Balances (spaceRate P ∘ lk)
  rate : ∀ n, Integrable (fun z : ℝ × ℝ => (P z.1 z.2).rate n)
    ((volume.restrict (Icc 0 H)).prod volume)
  gain : ∀ l, Integrable (fun z : ℝ × ℝ => (P z.1 z.2).gain l)
    ((volume.restrict (Icc 0 H)).prod volume)
  input : ∀ i, Integrable (fun z : ℝ × ℝ => (P z.1 z.2).input i)
    ((volume.restrict (Icc 0 H)).prod volume)

variable {a d k P}
theorem BookTrial.total (ht : BookTrial a d k P h B)
    (hV : 0 < V) (hh : 0 < h) (hB : 0 ≤ B) (hs : 24*spendCoeff h B*V < 1)
    (h₀ : a.total 0 + d.total 0 + k.total 0 ≤ V) :
    ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ V + 24*spendCoeff h B*V^2 := by
  apply TrialBand.trial_mass_of_solved a d k
    (fa := fun l t x => (P t x).rate (la l))
    (fd := fun i t x => (P t x).rate (ld i))
    (fk := fun r t x => (P t x).rate (lk r))
    ht.ba ht.bd ht.bk hV hh hB hs h₀
  intro t hmem _
  apply ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hmem.2)
  have hi : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ n, Integrable (fun x => (P s x).rate n) :=
    ae_all_iff.mpr fun n => (ht.rate n).prod_right_ae
  filter_upwards [hi, ht.rows] with s hsi hr
  refine ⟨fun l => hsi (la l),fun i => hsi (ld i),fun r => hsi (lk r),?_⟩
  filter_upwards [hr] with x hx
  obtain ⟨_,_,_,_,hrule⟩ := hx
  have he : Sum.elim (Sum.elim (fun l => (P s x).rate (la l)) (fun i => (P s x).rate (ld i)))
      (fun r => (P s x).rate (lk r)) = (P s x).rate := by
    funext n
    rcases n with (l|i)|r <;> rfl
  rw [he]
  exact hrule.costCell

omit [Fintype ι] in
theorem TrialBand.density_pos {j : SpeedBand} (F : TrialBand ι j H) {t : ℝ}
    (ht : t ∈ Icc 0 H) (x : ℝ) (l : ι) : 0 ≤ F.labelDensity t x l :=
  mul_nonneg (F.pos l t ht) (F.nonneg l _)

end Glass
