import Mathlib.Data.Finset.Basic

namespace Glass

/-- Ranks 0,1,2,3 stand for negative acoustic, contact, positive acoustic,
nonphysical. A change of strict order can occur only at the binary event.
Survivors of that event leave sorted by family, merging at equal rank. -/
structure MeetingOrder (ι : Type*) (N : ℕ) (L R : ℕ → Finset ι) where
  family : ι → Fin 4
  born : ι → ℕ
  died : ι → ℕ
  pos : ℕ → ι → ℕ
  incoming : ∀ n < N, ∀ i ∈ L n, ∀ j ∈ R n,
    born i ≤ n ∧ n < died i ∧ born j ≤ n ∧ n < died j ∧
    pos n i < pos n j ∧ family j ≤ family i ∧ (family i ≠ 1 ∨ family j ≠ 1)
  outgoing : ∀ n < N, ∀ i ∈ L n, ∀ j ∈ R n,
    n+1 < died i → n+1 < died j →
    pos (n+1) j ≤ pos (n+1) i ∧ (family i = family j → pos (n+1) i = pos (n+1) j)
  noSplit : ∀ n < N, ∀ i j, born i ≤ n → born j ≤ n →
    n+1 < died i → n+1 < died j → pos n i = pos n j → pos (n+1) i = pos (n+1) j
  flip : ∀ n < N, ∀ i j, born i ≤ n → born j ≤ n →
    n+1 < died i → n+1 < died j → pos n i < pos n j →
    pos (n+1) j < pos (n+1) i → i ∈ L n ∧ j ∈ R n

namespace MeetingOrder
variable {ι : Type*} {N : ℕ} {L R : ℕ → Finset ι}

theorem once (H : MeetingOrder ι N L R)
    (a : ℕ) (ha : a < N) (b : ℕ) (hb : b < N) (hab : a < b)
    (i : ι) (hi : i ∈ L a) (j : ι) (hj : j ∈ R a) :
    ¬ (i ∈ L b ∧ j ∈ R b) ∧ ¬ (j ∈ L b ∧ i ∈ R b) := by
  obtain ⟨h₁,_,h₂,_,_,hf,_⟩ := H.incoming a ha i hi j hj
  have h (di : b < H.died i) (dj : b < H.died j) :
      H.pos b j ≤ H.pos b i ∧ (H.family i = H.family j → H.pos b i = H.pos b j) := by
    suffices ∀ k, a+1 ≤ k → k ≤ b →
        H.pos k j ≤ H.pos k i ∧ (H.family i = H.family j → H.pos k i = H.pos k j)
      from this b hab le_rfl
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      exact H.outgoing a ha i hi j hj (by omega) (by omega)
    | succ n hn ih =>
      intro hn'
      obtain ⟨hle,heq⟩ := ih (by omega)
      have hs := H.noSplit n (by omega) i j (by omega) (by omega) (by omega) (by omega)
      refine ⟨?_,fun he => hs (heq he)⟩
      rcases hle.eq_or_lt with he|he
      · exact (hs he.symm).symm.le
      by_contra! hr
      obtain ⟨hl,hr'⟩ := H.flip n (by omega) j i (by omega) (by omega)
        (by omega) (by omega) he hr
      obtain ⟨_,_,_,_,_,he',_⟩ := H.incoming n (by omega) j hl i hr'
      exact he.ne (heq (by omega)).symm
  constructor
  · rintro ⟨hl,hr⟩
    obtain ⟨_,di,_,dj,hh,_⟩ := H.incoming b hb i hl j hr
    exact hh.not_ge (h di dj).1
  · rintro ⟨hl,hr⟩
    obtain ⟨_,dj,_,di,hh,he,_⟩ := H.incoming b hb j hl i hr
    exact hh.ne ((h di dj).2 (by omega)).symm

end MeetingOrder
end Glass

