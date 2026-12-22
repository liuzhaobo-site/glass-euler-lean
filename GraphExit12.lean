import GraphSweep12
noncomputable section
open Set Finset
namespace Glass.Evolution12.Run.Graph
open New12
variable {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
  {γ X δ C S D A V M : ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}

theorem exit_position (r : Run G ι γ X δ C S K m) (hX : X ≤ 4)
    {k : ℕ} (hk : k ≤ G.N) {j : Fin (G.b k).m} {l : ι} (hl : l ∈ r.occ k j.val)
    (hb : r.tr.birth l = 0) {t : ℝ} (ht : t ∈ Icc (G.t k) (G.t (k+1))) (ht' : 6 ≤ t) :
    (r.tr.order.family l = 0 → slabPos (G.b k) t j < 0) ∧
    (r.tr.order.family l = 2 → X < slabPos (G.b k) t j) := by
  obtain ⟨_,hd,he⟩ := r.mem_occ.mp hl
  have hh := ht.1
  clear ht
  rename' k => n, l => i, hk => hn, hb => hi, hh => ht
  have dir (k : ℕ) (hk : k ≤ n) :
      (r.tr.order.family i = 0 → G.velocity k (r.tr.order.pos k i) ≤ -(3/4)) ∧
      (r.tr.order.family i = 2 → 3/4 ≤ G.velocity k (r.tr.order.pos k i)) := by
    have hv := r.valid k (hk.trans hn) i (by omega) (by omega)
    let j := (⟨_,hv⟩ : Fin (G.b k).m)
    have hf := (r.aligned k (hk.trans hn) j i (by omega) (by omega) rfl).1
    have hw : G.velocity k (r.tr.order.pos k i) = (G.b k).s j := by
      simp [FrontHistory.velocity,hv,j]
    rw [hw]
    exact ⟨fun h => (r.speed k (hk.trans hn) j).2.2.1 (hf.symm.trans h),
      fun h => (r.speed k (hk.trans hn) j).2.2.2 (hf.symm.trans h)⟩
  have step (k : ℕ) (hk : k ≤ n) (s : ℝ) (hs : G.t k ≤ s)
      (hl : r.tr.order.family i = 0 → G.position k (G.t k) (r.tr.order.pos k i) ≤ X-G.t k*(3/4))
      (hr : r.tr.order.family i = 2 → G.t k*(3/4) ≤ G.position k (G.t k) (r.tr.order.pos k i)) :
      (r.tr.order.family i = 0 → G.position k s (r.tr.order.pos k i) ≤ X-s*(3/4)) ∧
      (r.tr.order.family i = 2 → s*(3/4) ≤ G.position k s (r.tr.order.pos k i)) := by
    obtain ⟨h₁,h₂⟩ := dir k hk
    rw [G.position_eq k s (G.t k)]
    constructor
    · intro he
      linarith only [hl he,mul_le_mul_of_nonneg_left (h₁ he) (sub_nonneg.mpr hs)]
    · intro he
      linarith only [hr he,mul_le_mul_of_nonneg_left (h₂ he) (sub_nonneg.mpr hs)]
  have start (k : ℕ) (hk : k ≤ n) :
      (r.tr.order.family i = 0 → G.position k (G.t k) (r.tr.order.pos k i) ≤ X-G.t k*(3/4)) ∧
      (r.tr.order.family i = 2 → G.t k*(3/4) ≤ G.position k (G.t k) (r.tr.order.pos k i)) := by
    induction k with
    | zero =>
      have h₀ := r.window i hi (by omega)
      rw [r.start] at h₀ ⊢
      simp only [zero_mul,sub_zero]
      exact ⟨fun _ => h₀.2,fun _ => h₀.1⟩
    | succ k ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      rw [r.follow (k := k) (by omega) i (by omega) (by omega)]
      exact step k (by omega) _ (r.time (Set.mem_Iic.mpr (by omega))
        (Set.mem_Iic.mpr (by omega)) (Nat.le_succ k)) h₁ h₂
  have h := step n le_rfl t ht (start n le_rfl).1 (start n le_rfl).2

  have hpos : G.position n t (r.tr.order.pos n i) = slabPos (G.b n) t j := by
    rw [he]
    simp [FrontHistory.position,j.isLt]
  rw [hpos] at h
  exact ⟨fun h₁ => (h.1 h₁).trans_lt (by linarith only [hX,ht']),
    fun h₂ => lt_of_lt_of_le (by linarith only [hX,ht']) (h.2 h₂)⟩

theorem label_mass (r : Run G ι γ X δ C S K m)
    (hD : WaveConstant γ D K) (h : r.Initial D A V M) :
    (∑ i with 0 < r.tr.birth i, r.w i) ≤ A*V ∧ r.tr.order.moving r.w G.N ≤ A := by
  have hp := (r.tr.order.prefix_mass r.w r.nonneg r.coeff r.small r.cost G.N le_rfl)
  have hn : 0 ≤ r.tr.order.moving r.w 0 := Finset.sum_nonneg fun i _ => r.nonneg i
  refine ⟨?_,by linarith only [hp.2.1,hn,(r.tr.order.moving_le r.w r.nonneg G.N).2,h.2.1]⟩
  let old := univ.filter (fun i => r.tr.order.born i ≤ 0)
  let all := univ.filter (fun i => r.tr.order.born i ≤ G.N)
  have hsub : old ⊆ all := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans (Nat.zero_le _)⟩
  have hset : univ.filter (fun i => 0 < r.tr.birth i) = all \ old := by
    ext i
    have ho : r.tr.order.born i = r.tr.birth i := rfl
    simp [all,old,ho,r.born i,Nat.pos_iff_ne_zero]
  rw [hset,sum_sdiff_eq_sub hsub]
  exact hp.1.trans (r.labels hD h).fresh

end Glass.Evolution12.Run.Graph
