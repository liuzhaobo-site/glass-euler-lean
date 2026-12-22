import BehindBand12
noncomputable section
open Finset
namespace Glass.Walk12.Chain.Base
open New12 Initial12 Evolution12 Interaction12 Refine12 StartRow12

variable {γ D δ ε C X : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)

theorem behind (sel : h.Selected m) (H : Box γ D ε K)
    (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (j : Fin (x.b 0).m) (hdir : orientation ((x.b 0).f j) = -1)
    (hpos : 2 ≤ slabPos (x.b 0) 0 j) (n : ℕ) (hn : n ≤ x.n)
    (t : ℝ) (ht : t ∈ Set.Icc (x.t n) (x.t (n+1))) (ht' : t ≤ 2)
    (hp : 0 < h.labels.weight (h.key j) n)
    (l : Fin (x.b n).m) (hl : h.labels.loc n (h.key j) = l.val)
    (i : Fin (x.b n).m) (hi : i ≤ l) (hx : slabPos (x.b n) t l - 3/8 ≤ slabPos (x.b n) t i) :
    ‖(x.b n).p i.val - (x.b n).p l.val‖ ≤ (D+1)*rearCost C (x.b 0) j.val := by
  obtain ⟨ha,hb⟩ := (h.rows n hn).faces
  have hm := between_faces ha hb t ht
  have hf := (jump_data (h.rows 0 (Nat.zero_le _)).legal j hdir).1
  have he := h.strip true sel hc hs n hn j hf hp hpos t ⟨ht.1,ht'⟩
  have hs' : h.path (h.key j) n t = slabPos (x.b n) t l := by
    simp [path,hl,FrontHistory.position,G]
  rw [hl,hs'] at he
  have hD := H.lip.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ D+1))
  apply strip_norm H (h.rows n hn).legal l i.val hi
  intro k hk hk'
  exact ⟨fun _ => hk'.ne,hx.trans (hm (show i ≤ k from hk))⟩

theorem behind_speed (sel : h.Selected m) (H : Box γ D ε K)
    (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (j : Fin (x.b 0).m) (hdir : orientation ((x.b 0).f j) = -1)
    (hpos : 2 ≤ slabPos (x.b 0) 0 j) (n : ℕ) (hn : n ≤ x.n)
    (t : ℝ) (ht : t ∈ Set.Icc (x.t n) (x.t (n+1))) (ht' : t ≤ 2)
    (hp : 0 < h.labels.weight (h.key j) n)
    (l : Fin (x.b n).m) (hl : h.labels.loc n (h.key j) = l.val)
    (i : Fin (x.b n).m) (hi : i ≤ l) (hx : slabPos (x.b n) t l - 3/8 ≤ slabPos (x.b n) t i)
    {b r : ℝ} (hb : b ∈ Set.Icc (0:ℝ) (1/8)) (hr : r ≤ 1/16)
    (ho : orientation ((x.b n).f l) = -1) (hm : |size ((x.b n).f l) - b| ≤ 2*r)
    (ha : ‖(x.b n).p (l.val+1)-base γ‖ ≤ r)
    (hu : rearCost C (x.b 0) j.val ≤ r)
    (hcub : 2*shockCoeff γ*(b+2*r)^3 ≤ 2*r)
    (hsm : (D+4)*r ≤ 1/16) :
    let z := (x.b n).p i.val
    |z.1 - b| ≤ (D+4)*r ∧ |z.2.2 - entropy γ (reference γ)| ≤ (D+4)*r ∧
      |acousticC γ z.1 z.2.2 - chi γ (2*b)| ≤ 4*((D+4)*r) + b^2 := by
  intro z
  have hD := H.lip.1
  have he := (h.behind sel H hc hs j hdir hpos n hn t ht ht' hp l hl i hi hx).trans
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ D+1))
  have hsize : size ((x.b n).f l) ≤ b+2*r := by linarith only [(abs_le.mp hm).2]
  have hg := H.gas
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sizes _).1 hsize 3) (mul_nonneg zero_le_two (shockCoeff_pos hg).le)
  obtain ⟨hq,hS⟩ := rear_bounds hg (h.rows n hn).legal l ho hm
    (by linarith only [hsize,hb.2,hr]) ha i.val he
  have hq' : |z.1-b| ≤ (D+4)*r := hq.trans_eq (by ring)
  have hS' : |z.2.2-entropy γ (reference γ)| ≤ (D+4)*r := hS.trans
    (by linarith only [h₁,hcub])
  exact ⟨hq',hS',rear_speed_error hg hb hsm hq' hS'⟩
end Glass.Walk12.Chain.Base
