import WeightSame12
import LinkRate12

/-! Combine the local acoustic and transverse estimates. Contacts have
no same-family flux and carry no same-family weight. The cutoff scale
enters only in the last term of the result. -/
noncomputable section
open Set Real
namespace Glass.MixedGrid12.Link

def demand (x y : Link) (i : Fin 3) (δ : ℝ) :=
  δ+x.rest i+(if i = 1 then 0 else |x.q i| * |y.q i|)

def price (x : Link) (P : Fin 3 → ℝ → ℝ) (κ s : ℝ) (j : Fin 3) :=
  priced κ (P j) s (x.c j) (x.q j)

def change (x y : Link) (P Q : Fin 3 → ℝ → ℝ) (κ s : ℝ) (j : Fin 3) :=
  y.price Q κ s j - x.price P κ s j

theorem demand_le (x y : Link) (i : Fin 3) (δ : ℝ) :
    x.demand y i δ ≤ x.load y i δ := by
  unfold demand load
  split
  · exact add_le_add_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _
  exact le_rfl

theorem demand_lower (x y : Link) (i : Fin 3) (δ : ℝ) :
    δ+x.rest i ≤ x.demand y i δ := by
  unfold demand
  apply le_add_of_nonneg_right
  split <;> positivity

structure Crossing (x y : Link) (d : Bool) (i : Fin 3) (s A α δ g : ℝ) : Prop where
  motion : Motion x y i s A |α| δ
  gap : 0 < g
  small : g ≤ 1
  thin : |x.q i| ≤ 1
  contact : i = 1 → x.c i = 0 ∧ y.c i = 0 ∧ s = 0
  fan : i ≠ 1 → 0 < α → |α| ≤ δ
  same : i ≠ 1 → |y.q i-(x.q i-orient d*α)| ≤ |α| / 2
  order : i ≠ 1 → g* |y.q i| -A*(δ+x.rest i) ≤ orient d*sgn (y.q i)*(x.c i-s)
  upper : i ≠ 1 → |x.c i-s| ≤ A*(|y.q i| +(δ+x.rest i))
  other : ∀ j, j ≠ i → |y.q j-x.q j| ≤ A* |α| *x.demand y i δ
  separated : ∀ j, j ≠ i → sideDelta d j (y.q j) i.castSucc * (x.c j-s) ≤ -g

variable {x y : Link} {i j : Fin 3} {s A α δ g κ H : ℝ} {d : Bool}
  {P Q : Fin 3 → ℝ → ℝ}

theorem Crossing.off (h : Crossing x y d i s A α δ g)
    (hp : ReservePair H |α| (fun v => sideDelta d j v i.castSucc) (P j) (Q j))
    (hk : 0 ≤ κ) (hH : κ*H ≤ 1) (hj : j ≠ i) :
    x.change y P Q κ s j ≤
      5*A^2* |α| *x.demand y i δ-κ* |α| *g* |x.q j| := by
  have hm := h.motion
  have hA := zero_le_one.trans hm.scale
  have hu := (x.rest_le hj).trans ((le_add_of_nonneg_left hm.mesh).trans (x.demand_lower y i δ))
  have hR := (abs_nonneg _).trans hu
  refine (hp.transverse hk (abs_nonneg _) hA (by positivity)
    (hm.speed j).1 (hm.speed_change j) (hm.speed j).2 (h.separated j hj)).trans ?_
  rw [abs_sub_comm (x.q j)]
  have h₀ := mul_le_mul_of_nonneg_right hH
    (show 0 ≤ |y.q j-x.q j| *A by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hH
    (show 0 ≤ |x.q j| *(A* |α|) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (h.other j hj) hA
  have h₃ := mul_le_mul_of_nonneg_right hu (show 0 ≤ A* |α| by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hm.scale (show 0 ≤ A* |α| *x.demand y i δ by positivity)
  linarith only [h₀,h₁,h₂,h₃,h₄]

theorem Crossing.core (h : Crossing x y d i s A α δ g)
    (hp : ReservePair H |α| (fun v => sideDelta d i v i.castSucc) (P i) (Q i))
    (hk : 0 ≤ κ) (hH : κ*H ≤ 1) (hu : κ* |x.q i| ≤ 1) (hα : κ* |α| ≤ 1) :
    x.change y P Q κ s i ≤
      240*A^4* |α| *x.demand y i δ-
      κ* |α| *g*(if i = 1 then 0 else |x.q i| * |y.q i|) := by
  have hm := h.motion
  have hA := zero_le_one.trans hm.scale
  have hE := add_nonneg hm.mesh (x.rest_nonneg i)
  by_cases hi : i = 1
  · obtain ⟨h₁,h₂,h₃⟩ := h.contact hi
    have hd := hE.trans (x.demand_lower y i δ)
    subst i
    simp only [change,price,priced,defectFlux,h₁,h₂,h₃,ite_true,sub_self,mul_zero,sub_zero]
    positivity
  have ha : A ≤ 8*A^4 := by
    have hh : A ≤ A^4 := by simpa using (pow_le_pow_right₀ hm.scale (by decide : 1 ≤ 4))
    linarith
  have hs := (sub_le_sub_left (mul_le_mul_of_nonneg_right ha hE) (g* |y.q i|)).trans (h.order hi)
  have hz := (h.upper hi).trans (mul_le_mul_of_nonneg_right ha (by positivity))
  simp only [side_same d i _ hi] at hp
  have hb := ReservePair.same_rate hp (hA.trans ha) hE
    (le_add_of_nonneg_right (x.rest_nonneg i)) h.gap.le
    (h.small.trans (hm.scale.trans ha)) hk hH hu hα (h.fan hi) (h.same hi) hs hz
    (hm.signed hi h.thin (h.upper hi))
  simp only [demand,hi,ite_false,change,price]
  exact hb.trans (le_of_eq (by ring))


theorem Crossing.rate (h : Crossing x y d i s A α δ g)
    (hp : ∀ j, ReservePair H |α| (fun v => sideDelta d j v i.castSucc) (P j) (Q j))
    (hk : 0 ≤ κ) (hH : κ*H ≤ 1) (hu : κ* |x.q i| ≤ 1) (hα : κ* |α| ≤ 1)
    (hκ : 250*A^4 ≤ κ*g) :
    (∑ j, y.price Q κ s j) - (∑ j, x.price P κ s j) ≤ 250*A^4*δ* |α| := by
  have hm := h.motion
  have hE := add_nonneg hm.mesh (x.rest_nonneg i)
  have hd := hE.trans (x.demand_lower y i δ)
  rw [← Finset.sum_sub_distrib]
  change (∑ j, x.change y P Q κ s j) ≤ _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine (add_le_add (h.core (hp i) hk hH hu hα)
    (Finset.sum_le_sum (fun j hj => h.off (hp j) hk hH (Finset.mem_erase.mp hj).1))).trans ?_
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    ← Finset.mul_sum]
  have he : ((Finset.univ : Finset (Fin 3)).card - 1) = 2 := by simp
  rw [he,two_nsmul]
  have ha := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hm.scale (by decide : 2 ≤ 4)) (mul_nonneg (abs_nonneg α) hd)
  have h₀ := mul_le_mul_of_nonneg_right hκ (mul_nonneg (abs_nonneg α)
    (sub_nonneg.mpr (show δ ≤ x.demand y i δ from
      (le_add_of_nonneg_right (x.rest_nonneg i)).trans (x.demand_lower y i δ))))
  unfold demand rest at ha h₀ ⊢
  linarith only [ha,h₀]

end Glass.MixedGrid12.Link

