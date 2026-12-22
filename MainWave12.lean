import Safe12
noncomputable section
namespace Glass.Walk12.Chain
open New12 Initial12 Interaction12 Evolution12 StartRow12 Finset

def leakage (C : ℝ) (b : SlabData) := 24*C*acoustic b*mass b + residual b

namespace Base
variable {γ δ ε C X : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)

theorem front (i : h.book.Key) (n : ℕ) (hn : n ≤ x.n)
    (hb : h.labels.birth i ≤ n) (hp : 0 < h.labels.weight i n) :
    ∃ j : Fin (x.b n).m, h.labels.loc n i = j.val ∧
      h.labels.dir i = orientation ((x.b n).f j) ∧
      h.labels.weight i n ≤ size ((x.b n).f j) := by
  have hv : h.labels.loc n i < (x.b n).m := h.record.rows.valid hn hb hp
  let j : Fin (x.b n).m := ⟨_,hv⟩
  have ht : h.labels.cohort.row n j.val = size ((x.b n).f j) := by
    rw [show h.labels.cohort.row n = atSite (x.b n) from h.record.rows.read n hn]
    simp [atSite]
  refine ⟨j,rfl,?_,?_⟩
  · obtain ⟨ha,hb'⟩ := h.labels.aligned hn hb hp
    obtain ⟨hc,hd⟩ := h.record.rows.names n hn j
    unfold Transfers.dir orientation
    rw [ha.trans hc,hb'.trans hd]
    rfl
  · rw [← ht]
    unfold Cohort.row
    apply single_le_sum (f := fun u => h.labels.weight u n) (a := i)
    · exact fun u _ => h.labels.nn u n
    · exact mem_filter.mpr ⟨mem_univ _,hb,rfl⟩

theorem main_wave (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (j : Fin (x.b 0).m) (hdir : orientation ((x.b 0).f j) = -1)
    (hpos : 2 ≤ slabPos (x.b 0) 0 j)
    (hbig : leakage C (x.b 0) < size ((x.b 0).f j)) (n : ℕ) (hn : n ≤ x.n) (ht : x.t n ≤ 2) :
    0 < h.labels.weight (h.key j) n ∧
    ∃ l : Fin (x.b n).m, h.labels.loc n (h.key j) = l.val ∧
      orientation ((x.b n).f l) = -1 ∧
      size ((x.b 0).f j) - leakage C (x.b 0) ≤ size ((x.b n).f l) ∧
      ∀ t ≥ x.t n, slabPos (x.b n) t l ∈
        Set.Icc (slabPos (x.b 0) 0 j + 3/4*t) (slabPos (x.b 0) 0 j + 5/4*t) := by
  have he := h.row_loss sel hc hs hn ht {j} (by simpa using And.intro hdir hpos)
  rw [sum_singleton,sum_singleton] at he
  have hlow : size ((x.b 0).f j) - leakage C (x.b 0) ≤ h.labels.weight (h.key j) n :=
    sub_le_comm.mp he
  have hp := (sub_pos.mpr hbig).trans_le hlow
  have hb := (h.key_data j).1
  have hd := (h.launch j).2.1.trans hdir
  have hf : h.labels.kind (h.key j) = 2 := by
    by_contra hne
    norm_num [Transfers.dir,hne] at hd
  obtain ⟨l,hl,ho,hw⟩ := h.front _ n hn (hb.trans_le (Nat.zero_le _)) hp
  refine ⟨hp,l,hl,ho.symm.trans hd,hlow.trans hw,?_⟩
  intro t hu
  have hx := h.cone _ hb hf n hn hp hu
  rw [(h.launch j).2.2] at hx
  simpa [path,hl,FrontHistory.position,G] using hx
end Base
end Glass.Walk12.Chain

