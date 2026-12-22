import Replace12
import Next.TrackingStage

open Set Filter
open scoped Topology
namespace Glass.New12
noncomputable section

/-- Re-choose velocities at the left face without changing the spatial data. -/
def restart (b : SlabData) (t : ℝ) (v : Fin b.m → ℝ) : SlabData :=
  ⟨b.m,b.p,b.f,v,fun i => slabPos b t i-v i*t⟩

variable {b : SlabData} {t : ℝ} {v : Fin b.m → ℝ}

theorem restart_front (b : SlabData) (t : ℝ) (v : Fin b.m → ℝ) (r : ℝ) :
    slabPos (restart b t v) r = frontAt (slabPos b t) v (r-t) := by
  funext i
  simp only [slabPos,restart,frontAt]
  ring

theorem restart_eq (b : SlabData) (t : ℝ) (v : Fin b.m → ℝ) :
    slabPos (restart b t v) t = slabPos b t := by
  rw [restart_front]
  funext i
  simp [frontAt]

theorem restart_profile (γ : ℝ) (b : SlabData) (t : ℝ) (v : Fin b.m → ℝ) :
    slabProfile γ (restart b t v) t = slabProfile γ b t := by
  unfold slabProfile
  rw [restart_eq]
  rfl

def Incident (b : SlabData) (t : ℝ) (i j : Fin b.m) : Prop :=
  j.val = i.val+1 ∧ slabPos b t i = slabPos b t j ∧ b.s j < b.s i

def Stops (b : SlabData) (t : ℝ) : Prop :=
  Monotone (slabPos b t) ∧
  (∃ i j, Incident b t i j) ∧
  ∀ i j, i < j → slabPos b t i = slabPos b t j → Incident b t i j

/-- Absolute time of the next stop. Disjoint simultaneous interactions
are allowed, but a triple point cannot occur. -/
theorem next_stop {T ε V : ℝ} (H : Finset (Fin b.m)) (u : Fin b.m → ℝ)
    (P : (Fin b.m → ℝ) → Prop) (ht : t < T) (he : 0 < ε)
    (hm : Monotone (slabPos b t))
    (hu : ∀ i j, i < j → slabPos b t i = slabPos b t j → u i < u j)
    (hk : ∀ i ∈ H, u i = 0 ∨ u i = V) (hp : ∀ᶠ v in 𝓝 u, P v) :
    ∃ (v : Fin b.m → ℝ) (r : ℝ), t < r ∧ r ≤ T ∧ P v ∧
      (∀ i ∈ H, v i = u i) ∧ (∀ i, |v i-u i| < ε) ∧
      (∀ i j, u i < u j → v i < v j) ∧
      (∀ s ∈ Ioo t r, StrictMono (slabPos (restart b t v) s)) ∧
      Monotone (slabPos (restart b t v) r) ∧
      (r = T ∨ Stops (restart b t v) r) := by
  obtain ⟨v,hfix,hP,hε,ho,hcase⟩ := tracking_stage H hm hu hk hp he (sub_pos.mpr ht)
  rcases hcase with h|⟨a,ha,hbefore,hm',⟨i,j,hij,hh⟩,hall⟩
  · refine ⟨v,T,ht,le_rfl,hP,hfix,hε,ho,?_,?_,Or.inl rfl⟩
    · intro s hs
      rw [restart_front]
      exact h _ ⟨sub_pos.mpr hs.1,by linarith only [hs.2]⟩
    · rw [restart_front]
      exact (h _ ⟨sub_pos.mpr ht,le_rfl⟩).monotone
  have ht' : t < t+a := lt_add_of_pos_right _ ha.1
  have he' : t+a ≤ T := by linarith only [ha.2]
  have heq : slabPos (restart b t v) (t+a) = frontAt (slabPos b t) v a := by
    rw [restart_front,add_sub_cancel_left]
  have hr : Monotone (slabPos (restart b t v) (t+a)) := heq.symm ▸ hm'
  have hp' (i j : Fin b.m) (hi : i < j)
      (hj : frontAt (slabPos b t) v a i = frontAt (slabPos b t) v a j) :
      Incident (restart b t v) (t+a) i j := by
    obtain ⟨hc,hv⟩ := hall i j hi hj
    refine ⟨?_,by rw [heq]; exact hj,hv⟩
    by_contra hne
    exact hc.2 (c := ⟨i.val+1,by omega⟩) (show i.val < i.val+1 by omega) (show i.val+1 < j.val by omega)
  refine ⟨v,t+a,ht',he',hP,hfix,hε,ho,?_,hr,Or.inr ⟨hr,⟨i,j,hp' i j hij hh⟩,?_⟩⟩
  · intro s hs
    rw [restart_front]
    exact hbefore _ ⟨sub_pos.mpr hs.1,by linarith only [hs.2]⟩
  · intro i j hi hj
    rw [heq] at hj
    exact hp' i j hi hj
/-- At a stop the old position function and hit equality are determined by the row. -/
def replaceAt {i j : Fin b.m} (hm : Monotone (slabPos b t)) (h : Incident b t i j)
    (s : Splice) (hk : s.k = i.val)
    (p : ℕ → ℝ × ℝ × ℝ) (hp : p 0 = b.p i.val) (hq : p s.w = b.p (j.val+1))
    (f : Fin s.w → SliceFront) (u : ℕ → ℝ) : Replace b t s where
  room := by have := h.1; omega
  x k := if h : k < b.m then slabPos b t ⟨k,h⟩ else 0
  coord k := by simp
  mono := by
    intro k hk l hl hkl
    simp only [mem_Iio] at hk hl
    simp only [dite_eq_left hk,dite_eq_left hl]
    exact hm (show (⟨k,hk⟩ : Fin b.m) ≤ ⟨l,hl⟩ from hkl)
  hit := by rw [hk,← h.1]; simpa using h.2.1
  localState := p
  left := by rw [hk]; exact hp
  right := by rw [hk,show i.val+2=j.val+1 by have := h.1; omega]; exact hq
  localFront := f
  velocity := u

/-- Split an incident pair into the data required by the splice's
approach and nonstationarity fields. -/
theorem incident_families {i j : Fin b.m} (h : Incident b t i j)
    (hs : ∀ l, let a := Evolution12.family (b.f l)
      (a = 0 → b.s l < 0) ∧ (a = 1 → b.s l = 0) ∧
      (a = 2 → b.s l ∈ Ioo (0:ℝ) 2) ∧ (a = 3 → b.s l = 2)) :
    Evolution12.family (b.f j) ≤ Evolution12.family (b.f i) ∧
      (Evolution12.family (b.f i) ≠ 1 ∨ Evolution12.family (b.f j) ≠ 1) := by
  have hv := h.2.2
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hs i
  obtain ⟨g₀,g₁,g₂,g₃⟩ := hs j
  constructor
  · by_contra! hlt
    have hi : Evolution12.family (b.f i) = 0 ∨ Evolution12.family (b.f i) = 1 ∨
        Evolution12.family (b.f i) = 2 := by omega
    have hj : Evolution12.family (b.f j) = 1 ∨ Evolution12.family (b.f j) = 2 ∨
        Evolution12.family (b.f j) = 3 := by omega
    rcases hi with a|a|a <;> rcases hj with d|d|d
    · linarith [h₀ a,g₁ d]
    · linarith [h₀ a,(g₂ d).1]
    · linarith [h₀ a,g₃ d]
    · omega
    · linarith [h₁ a,(g₂ d).1]
    · linarith [h₁ a,g₃ d]
    · omega
    · omega
    · linarith [(h₂ a).2,g₃ d]
  · by_contra! h'
    linarith [h₁ h'.1,g₁ h'.2]

end
end Glass.New12
