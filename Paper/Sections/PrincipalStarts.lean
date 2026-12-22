import Paper.Sections.EntrySquare
import Paper.Sections.Bootstrap

/-! §9.1. There is only one principal wave per dyadic interval in each
generation, although many finer mesh cells can be assigned to that wave.
With generations indexed from zero through n, the lattice spacing is
32 / 2^(n+1), including at negative dyadic indices. -/
open Set
namespace Glass

variable {H : ℝ} {L N n : ℕ} {κ ν : Type}
    {F : MeshRun (Fin L) κ ν N n H}
    {i : Fin (n+1) → Fin (10*N) → κ} {S : Finset κ}

def DyadicUnique (i : Fin (n+1) → Fin (10*N) → κ) : Prop :=
  ∀ j u v, ⌊(2:ℝ)^j.val * meshCenter N u⌋ = ⌊(2:ℝ)^j.val * meshCenter N v⌋ →
    i j u = i j v

theorem PrincipalTable.start_gap (hp : PrincipalTable F i S)
    (hcover : ∀ a ∈ S, ∃ j u, i j u = a) (hu : DyadicUnique i) :
    meshWidth 0 N < 32/(2:ℝ)^(n+1) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 32/(2:ℝ)^(n+1) ≤ |F.d.X a 0 - F.d.X b 0| := by
  constructor
  · apply lt_of_le_of_lt (hp.fine (Fin.last n))
    rw [Fin.val_last,pow_succ]
    field_simp
    norm_num
  intro a ha b hb hab
  obtain ⟨j,u,rfl⟩ := hcover a ha
  obtain ⟨k,v,rfl⟩ := hcover b hb
  rw [hp.start,hp.start]
  apply dyadic_index_separation j.isLt k.isLt
  by_cases hj : j.val = k.val
  · have h := Fin.ext hj
    subst k
    exact Or.inr fun he => hab (hu j u v he)
  · exact Or.inl hj

theorem PrincipalTable.starts (hp : PrincipalTable F i S)
    (hcover : ∀ a ∈ S, ∃ j u, i j u = a) (hu : DyadicUnique i) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → meshWidth 0 N < |F.d.X a 0 - F.d.X b 0| := by
  obtain ⟨hw,hd⟩ := hp.start_gap hcover hu
  exact fun a ha b hb hab => hw.trans_le (hd a ha b hb hab)

theorem PrincipalTable.starts_subtype (hp : PrincipalTable F i S)
    (hcover : ∀ a ∈ S, ∃ j u, i j u = a) (hu : DyadicUnique i) :
    ∀ a b : S, a ≠ b → meshWidth 0 N < |F.d.X a 0 - F.d.X b 0| :=
  fun a b hab => hp.starts hcover hu a a.property b b.property (fun he => hab (Subtype.ext he))

theorem PrincipalTable.starts_image [DecidableEq κ] (hp : PrincipalTable F i S)
    (he : S = Finset.univ.image (Function.uncurry i)) (hu : DyadicUnique i) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → meshWidth 0 N < |F.d.X a 0 - F.d.X b 0| := by
  refine hp.starts (fun a ha => ?_) hu
  rw [he] at ha
  obtain ⟨⟨j,u⟩,_,hj⟩ := Finset.mem_image.mp ha
  exact ⟨j,u,hj⟩

theorem PrincipalTable.dyadic_unique (hp : PrincipalTable F i S)
    (p : κ → Option (Fin (n+1))) (hl : ∀ j u, p (i j u) = some j)
    (hinj : ∀ j, InjOn (fun a => F.d.X a 0) {a | p a = some j}) : DyadicUnique i := by
  intro j u v he
  apply hinj j (hl j u) (hl j v)
  change F.d.X (i j u) 0 = F.d.X (i j v) 0
  rw [hp.start,hp.start,dyadic,dyadic,he]

/-- The generation index of each designated wave follows from its
prescribed initial mass. Injectivity within this generation is the
only uniqueness property needed of the generation data. -/
theorem PrincipalTable.unique_of_actual [Fintype κ] [Fintype ν]
    {γ c b : ℝ} {J : Finset (Fin L)} {tag : CellTag (Fin L) N n}
    {W : Weights N c b} {r : Fin (10*N) → ν} {y : ν → ℝ} {O : Finset κ}
    {φ : ℝ → ℝ} {g : Fin L → Option (Fin (n+1))} {p : κ → Option (Fin (n+1))}
    {cell : Fin L → Fin (10*N)} (hp : PrincipalTable F i S)
    (ha : AllPass γ J tag W F r i y O φ) (hb : 0 < b)
    (hgen : ActualGeneration F.a F.d F.k c b g p cell F.W) : DyadicUnique i := by
  refine hp.dyadic_unique p (fun j u => ?_) hgen.inj
  cases he : p (i j u) with
  | none =>
    have h := hgen.ordinary _ he
    rw [ha.mass] at h
    exact (ne_of_gt (by positivity : 0 < b / 4^j.val) h).elim
  | some k =>
    have hm : b / 4^j.val = b / 4^k.val :=
      (ha.mass j u).symm.trans (hgen.principal k _ he)
    have h := (div_eq_div_iff (by positivity) (by positivity)).mp hm
    exact congrArg some (Fin.ext ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 4)).injective
      (mul_left_cancel₀ hb.ne' h)))

end Glass
