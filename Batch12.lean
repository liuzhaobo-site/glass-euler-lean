import Stage12
open Set
namespace Glass.New12

/-- Positions where a fresh group cannot fly apart in the proposed order. -/
def Tangled (b : SlabData) (t z : ℝ) : Prop :=
  ∃ i j : Fin b.m, i < j ∧ slabPos b t i = z ∧ slabPos b t j = z ∧ b.s j ≤ b.s i

theorem collision_sites_finite (b : SlabData) (t : ℝ) : Set.Finite {z | Tangled b t z} := by
  refine (Set.finite_range (slabPos b t)).subset ?_
  rintro z ⟨i,_,_,h,_⟩
  exact ⟨i,h⟩

namespace Replace
variable {b : SlabData} {t : ℝ} {s : Splice} (d : Replace b t s)

/-- The incoming pair is isolated at its spatial site. -/
def Isolated : Prop :=
  ∀ i : Fin b.m, slabPos b t i = d.x s.k → i.val = s.k ∨ i.val = s.k+1

def LocalSpeeds : Prop :=
  (∀ i : Fin b.m, i.val < s.k → d.velocity i.val = b.s i) ∧
  (∀ i : Fin b.m, s.k+2 ≤ i.val → d.velocity (i.val-2+s.w) = b.s i) ∧
  ∀ i j, s.k ≤ i → i < j → j < s.k+s.w → d.velocity i < d.velocity j

theorem site_resolved (hi : d.Isolated) (hs : d.LocalSpeeds) :
    ¬ Tangled d.row t (d.x s.k) := by
  have hmid (i : Fin d.row.m) (he : slabPos d.row t i = d.x s.k) :
      s.k ≤ i.val ∧ i.val < s.k+s.w := by
    have hr := d.room
    have hb : i.val < b.m-2+s.w := i.isLt
    rw [d.pos] at he
    unfold coord' at he
    split_ifs at he with h h'
    · have H := hi ⟨i.val,by omega⟩ ((d.coord _).trans he)
      simp only at H
      omega
    · omega
    · have H := hi ⟨i.val-s.w+2,by omega⟩ ((d.coord _).trans he)
      simp only at H
      omega
  rintro ⟨i,j,hij,h₁,h₂,hv⟩
  exact (hs.2.2 i.val j.val (hmid _ h₁).1 hij (hmid _ h₂).2).not_ge hv

theorem outside (hs : d.LocalSpeeds) {z : ℝ} (hz : z ≠ d.x s.k)
    (i : Fin d.row.m) (h : slabPos d.row t i = z) :
    ∃ j : Fin b.m, slabPos b t j = z ∧ b.s j = d.row.s i ∧
      ((i.val < s.k ∧ j.val = i.val) ∨ (s.k+s.w ≤ i.val ∧ j.val = i.val-s.w+2)) := by
  have hr := d.room
  have hb : i.val < b.m-2+s.w := i.isLt
  rw [d.pos] at h
  unfold coord' at h
  split_ifs at h with h₁ h₂
  · let j : Fin b.m := ⟨i.val,by omega⟩
    exact ⟨j,(d.coord j).trans h,(hs.1 j h₁).symm,Or.inl ⟨h₁,rfl⟩⟩
  · exact (hz h.symm).elim
  · let j : Fin b.m := ⟨i.val-s.w+2,by omega⟩
    refine ⟨j,(d.coord j).trans h,?_,Or.inr ⟨by omega,rfl⟩⟩
    have he := hs.2.1 j (by unfold j; simp; omega)
    rw [show j.val-2+s.w = i.val by unfold j; dsimp; omega] at he
    exact he.symm

theorem fewer (hi : d.Isolated) (hs : d.LocalSpeeds)
    {z : ℝ} (h : Tangled d.row t z) : z ≠ d.x s.k ∧ Tangled b t z := by
  have hz : z ≠ d.x s.k := fun e => d.site_resolved hi hs (e ▸ h)
  obtain ⟨i,j,hij,h₁,h₂,hv⟩ := h
  obtain ⟨l,hl,sl,il⟩ := d.outside hs hz i h₁
  obtain ⟨r,hr,sr,jr⟩ := d.outside hs hz j h₂
  refine ⟨hz,l,r,?_,hl,hr,by rwa [sr,sl]⟩
  change i.val < j.val at hij
  change l.val < r.val
  rcases il with h|h <;> rcases jr with a|a <;> omega

end Replace
/-- A chain of local Riemann replacements at one fixed time. -/
inductive Batch (t : ℝ) : SlabData → SlabData → ℕ → Prop
  | done (b) : Batch t b b 0
  | step {b c : SlabData} {s : Splice} {n : ℕ} (d : Replace b t s)
      (hi : d.Isolated) (hs : d.LocalSpeeds) (tail : Batch t d.row c n) : Batch t b c (n+1)

theorem Batch.profile {b c : SlabData} {n : ℕ} {t : ℝ} (h : Batch t b c n) (γ : ℝ) :
    slabProfile γ b t = slabProfile γ c t := by
  induction h with
  | done => rfl
  | step d _ _ _ ih => exact (d.profile γ).trans ih

/-- Local resolution suffices. At most one step per original site is needed,
even if a replacement produces many fronts or none. -/
theorem batch_resolve (b : SlabData) (t : ℝ) (Good : SlabData → Prop)
    (hb : Good b) (hm : Monotone (slabPos b t))
    (step : ∀ c, Good c → Monotone (slabPos c t) → ∀ z, Tangled c t z →
      ∃ (s : Splice) (d : Replace c t s), d.x s.k = z ∧ d.Isolated ∧
        d.LocalSpeeds ∧ Good d.row) :
    ∃ c n, n ≤ b.m ∧ Batch t b c n ∧ Good c ∧ Monotone (slabPos c t) ∧
      ∀ i j, i < j → slabPos c t i = slabPos c t j → c.s i < c.s j := by
  classical
  suffices aux : ∀ k : ℕ, ∀ S : Finset ℝ, S.card ≤ k → ∀ a, Good a → Monotone (slabPos a t) →
      (∀ z, Tangled a t z → z ∈ S) →
      ∃ c n, n ≤ k ∧ Batch t a c n ∧ Good c ∧ Monotone (slabPos c t) ∧
        ∀ i j, i < j → slabPos c t i = slabPos c t j → c.s i < c.s j by
    refine aux b.m (Finset.univ.image (slabPos b t)) ?_ b hb hm ?_
    · exact Finset.card_image_le.trans (by simp)
    · rintro z ⟨i,_,_,h,_⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩
  intro k
  induction k with
  | zero =>
    intro S hk a ha hma hS
    refine ⟨a,0,le_rfl,.done a,ha,hma,?_⟩
    intro i j hij he
    by_contra! hbad
    have hx := hS _ ⟨i,j,hij,he,rfl,hbad⟩
    exact (Finset.card_pos.mpr ⟨_,hx⟩).not_ge hk
  | succ k ih =>
    intro S hk a ha hma hS
    by_cases h : ∀ i j, i < j → slabPos a t i = slabPos a t j → a.s i < a.s j
    · exact ⟨a,0,Nat.zero_le _,.done a,ha,hma,h⟩
    push Not at h
    obtain ⟨i,j,hij,he,hbad⟩ := h
    have hq : Tangled a t (slabPos a t j) := ⟨i,j,hij,he,rfl,hbad⟩
    obtain ⟨s,d,hz,hi,hs,hd⟩ := step a ha hma _ hq
    have hcard : (S.erase (slabPos a t j)).card ≤ k := by
      rw [Finset.card_erase_of_mem (hS _ hq)]
      omega
    obtain ⟨c,n,hn,hbatch,hc,hcm,horder⟩ :=
      ih _ hcard d.row hd d.sorted (fun z h => Finset.mem_erase.mpr
        ⟨hz ▸ (d.fewer hi hs h).1,hS z (d.fewer hi hs h).2⟩)
    exact ⟨c,n+1,Nat.succ_le_succ hn,.step d hi hs hbatch,hc,hcm,horder⟩

end Glass.New12
#print axioms Glass.New12.batch_resolve
namespace Glass.New12

/-- No additional isolation hypothesis is needed at the first stop. -/
theorem isolated_of_stop {b : SlabData} {s : Splice} {t : ℝ}
    (h : Stops b t) (d : Replace b t s) : d.Isolated := by
  have hr := d.room
  let i : Fin b.m := ⟨s.k,by omega⟩
  let j : Fin b.m := ⟨s.k+1,by omega⟩
  have hx : slabPos b t i = d.x s.k := d.coord i
  have hy : slabPos b t j = d.x s.k := (d.coord j).trans d.hit.symm
  intro a ha
  rcases lt_trichotomy a i with h₁|h₁|h₁
  · have he := (h.2.2 a j (h₁.trans (show i < j from Nat.lt_succ_self _)) (ha.trans hy.symm)).1
    change s.k+1 = a.val+1 at he
    change a.val < s.k at h₁
    omega
  · exact Or.inl (congrArg Fin.val h₁)
  · exact Or.inr (h.2.2 i a h₁ (hx.trans ha.symm)).1

end Glass.New12

namespace Glass.New12
open Set Filter
open scoped Topology

/-- One complete advance including all zero-duration binary replacements.
The predicate P can impose open strict inequalities at the next flight. -/
theorem advance {t T V ε : ℝ} (b : SlabData) (Good : SlabData → Prop)
    (H : ∀ c : SlabData, Finset (Fin c.m)) (P : ∀ c : SlabData, (Fin c.m → ℝ) → Prop)
    (hb : Good b) (hm : Monotone (slabPos b t)) (ht : t < T) (he : 0 < ε)
    (step : ∀ c, Good c → Monotone (slabPos c t) → ∀ z, Tangled c t z →
      ∃ (s : Splice) (d : Replace c t s), d.x s.k = z ∧ d.Isolated ∧
        d.LocalSpeeds ∧ Good d.row)
    (fixed : ∀ c, Good c → ∀ i ∈ H c, c.s i = 0 ∨ c.s i = V)
    (window : ∀ c, Good c → ∀ᶠ v in 𝓝 c.s, P c v) :
    ∃ (c : SlabData) (n : ℕ) (v : Fin c.m → ℝ) (r : ℝ),
      Batch t b c n ∧ n ≤ b.m ∧ Good c ∧ P c v ∧ t < r ∧ r ≤ T ∧
      (∀ i ∈ H c, v i = c.s i) ∧ (∀ i, |v i-c.s i| < ε) ∧
      (∀ γ, slabProfile γ b t = slabProfile γ (restart c t v) t) ∧
      (∀ s ∈ Ioo t r, StrictMono (slabPos (restart c t v) s)) ∧
      Monotone (slabPos (restart c t v) r) ∧
      (r = T ∨ Stops (restart c t v) r) := by
  obtain ⟨c,n,hn,chain,hc,hcm,hord⟩ := batch_resolve b t Good hb hm step
  obtain ⟨v,r,htr,hrT,hv,hf,hδ,_,hs,hr,hend⟩ :=
    next_stop (H c) c.s (P c) ht he hcm hord (fixed c hc) (window c hc)
  exact ⟨c,n,v,r,chain,hn,hc,hv,htr,hrT,hf,hδ,
    fun γ => (chain.profile γ).trans (restart_profile γ c t v).symm,hs,hr,hend⟩

end Glass.New12

#print axioms Glass.New12.advance
