import Walk12
import NextRow12

/-! Realize a walk edge on an actual Euler successor. Off the finite
input row the rate is zero, so every positive rate has a valid origin. -/

noncomputable section
namespace Glass.Refine12.Refined
open New12 Initial12 Interaction12 Evolution12 Thin12 Walk12
variable {γ δ ε C t r : ℝ} {K : Set Point} {b c : SlabData} {u w : Fin b.m}
  {hi : Incident b t u w} {h : RowOK γ δ K b} {flag : Bool}
  (e : Refined γ δ ε C K flag hi h)

theorem born_nn (j : ℕ) : 0 ≤ e.parts.born j := by
  unfold Replace.Portions.born
  split
  · exact e.T.nonneg _
  exact le_rfl

theorem born_support {B : ℕ} (hδ : 0 < δ) (hε : 0 < ε)
    (hB : 2*cap ε (δ/4)+2 ≤ B) (j : ℕ) (hp : 0 < e.parts.born j) :
    j ∈ Set.Ico u.val (u.val+B) := by
  unfold Replace.Portions.born at hp
  split at hp
  · rename_i hj
    exact ⟨hj.1,hj.2.trans_le (Nat.add_le_add_left ((e.width hδ hε).trans hB) _)⟩
  exact (lt_irrefl _ hp).elim

variable {e}
namespace Successor
variable (s : e.Successor 8 c r)
include s

theorem row : Walk12.Row γ δ K c t r :=
  ⟨s.time.1,s.time.2,s.legal,s.tails,s.faces,s.binary,s.incident⟩

theorem labels (j : Fin (splice hi h e.U.F).w) :
    fam c (u.val+j.val) = family (e.d.localFront j) := by
  let σ := splice hi h e.U.F
  have hk : σ.k = u.val := rfl
  have hr : σ.k+2 ≤ b.m := e.d.room
  have hj : j.val < σ.w := j.isLt
  have hn : u.val+j.val < e.d.row.m := by
    change u.val+j.val < b.m-2+σ.w
    omega
  have hc := hn.trans_eq s.length.symm
  let i : Fin e.d.row.m := ⟨u.val+j.val,hn⟩
  have he : e.d.row.f i = e.d.localFront j := by
    have hi' : i.val = u.val+j.val := rfl
    have hb : ¬ i.val < (splice hi h e.U.F).k := by change ¬ i.val < σ.k; omega
    have hm : i.val < (splice hi h e.U.F).k+(splice hi h e.U.F).w := by
      change i.val < σ.k+σ.w
      omega
    change e.d.front' i = _
    unfold Replace.front'
    rw [dite_eq_right hb,dite_eq_left hm]
    exact congrArg e.d.localFront (Fin.ext (show i.val-σ.k = j.val by omega))
  rw [fam,dite_eq_left hc]
  exact (s.names ⟨_,hc⟩ i rfl).1.trans (congrArg family he)

theorem edge (smallL : C*size (b.f u) < 1) (smallR : C*size (b.f w) < 1/2) :
    Nonempty (Edge γ δ ε C K b c t (splice hi h e.U.F)
      (fun i => if i < b.m then e.parts.rate i else 0) e.parts.born flag) := by
  refine ⟨⟨u,w,hi,h,e,rfl,fun j hj => ite_eq_left hj,fun _ => rfl,s.labels,
    smallL,smallR,s.next,?_,?_,?_,?_,s.profile,?_,?_⟩⟩
  · intro j
    by_cases hj : j < b.m
    · rw [ite_eq_left hj]
      exact e.parts.rate_mem j
    rw [ite_eq_right hj]
    exact ⟨le_rfl,zero_le_one⟩
  · change fam b u.val = family (b.f u)
    simp [fam]
  · change fam b (u.val+1) = family (b.f w)
    rw [← hi.1]
    simp [fam]
  · intro j hp
    have hj : j < b.m := by
      by_contra hn
      rw [ite_eq_right hn] at hp
      exact (lt_irrefl _ hp)
    rw [ite_eq_left hj] at hp
    obtain ⟨hf,i,hpos,hf',hm'⟩ := s.moves ⟨j,hj⟩ hp
    change i.val = (splice hi h e.U.F).shift j at hpos
    refine ⟨hf,?_,?_⟩
    · rw [← hpos,fam,fam,dite_eq_left i.isLt,dite_eq_left hj]
      exact hf'
    rw [← hpos,mark,mark,dite_eq_left i.isLt,dite_eq_left hj]
    exact hm'
  · intro j hf
    obtain ⟨i,he,hp⟩ := s.position j hf
    rw [← he,pos,dite_eq_left i.isLt]
    exact hp
  · intro j hp hsize
    obtain ⟨i,hi',hr,hpos,hg⟩ := s.follows j hp hsize
    exact ⟨i,hi',by simpa only [ite_eq_left i.isLt] using hr,hpos,hg⟩

end Successor
end Glass.Refine12.Refined

