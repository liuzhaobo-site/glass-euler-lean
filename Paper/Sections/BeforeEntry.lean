import Paper.Sections.EntryAlong
import Paper.Sections.EntrySquare

/-! §9.1. Earlier assigned meetings, including the full overlap of the
two leaves, precede the first entry of their target into the region. -/
open Set
namespace Glass

variable {H : ℝ} {H₀ : ℝ → ℝ} {L : ℕ}

section
variable {σ : Type} [Fintype σ] [Nonempty σ] {D : σ → ℝ → ℝ} {X : Fin L → ℝ → ℝ}
    {k j : ℕ} {l : Fin L} {i : σ} {w y τ : ℝ}

theorem EntrySystem.before_entry_of_near
    (he : EntrySystem H (groupWeight H₀ w (fun i => X i 0)) (waveInside D H j X))
    (hsmall : w ≤ (1/(2:ℝ)^j)/8) (hkj : k < j)
    (hstart : D i 0 = dyadic H k y) (ht : τ ∈ Icc 0 H)
    (hd : |D i τ - y| ≤ w) (hx : |X l τ - y| ≤ w)
    (hsep : ∀ u, D u 0 ≤ D i 0 → (D i 0 - D u 0)/2 ≤ D i τ - D u τ)
    (hend : Entered (groupWeight H₀ w (fun i => X i 0)) (waveInside D H j X) l H) :
    τ < firstEntry H (groupWeight H₀ w (fun i => X i 0)) (waveInside D H j X) l := by
  by_contra! h
  have hi := (he.entered_iff hend ht).mpr h l ((he.equiv τ ht).refl l)
  exact (entryPsi_earlier hkj hsmall hstart hsep hd hx).not_ge
    (hi.resolve_left (by omega : j ≠ 0))

theorem EntrySystem.before_entry
    (he : EntrySystem H (groupWeight H₀ w (fun i => X i 0)) (waveInside D H j X))
    (hw : 0 < w) (hsmall : w ≤ (1/(2:ℝ)^j)/8) (hkj : k < j)
    (hstart : D i 0 = dyadic H k y) (ht : τ ∈ Icc 0 H)
    (hd : D i τ = y) (hx : X l τ = y)
    (hsep : ∀ u, D u 0 ≤ D i 0 → (D i 0 - D u 0)/2 ≤ D i τ - D u τ)
    (hend : Entered (groupWeight H₀ w (fun i => X i 0)) (waveInside D H j X) l H) :
    τ < firstEntry H (groupWeight H₀ w (fun i => X i 0)) (waveInside D H j X) l :=
  he.before_entry_of_near hsmall hkj hstart ht (by simpa [hd] using hw.le)
    (by simpa [hx] using hw.le) hsep hend

end

variable {γ c b : ℝ} {κ ν : Type} [Fintype κ] [Fintype ν] {N n : ℕ}
    {J : Finset (Fin L)} {tag : CellTag (Fin L) N n}
    {F : MeshRun (Fin L) κ ν N n H} {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
    {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
    {y : ν → ℝ} {O S : Finset κ} [Nonempty (↥S)] {φ : ℝ → ℝ}

theorem AllPass.before_entry (ha : AllPass γ J tag W F r i y O φ)
    (hi : F.Seeded J z tag) (hz : F.update J c b = z)
    (hp : PrincipalTable F i S) (hc : IsCutProfile H₀)
    {k j : Fin (n+1)} (hkj : k < j) (u : Fin (10*N))
    (hsep : ∀ v : S, F.d.X v 0 ≤ F.d.X (i k u) 0 →
      (F.d.X (i k u) 0 - F.d.X v 0)/2 ≤
        F.d.X (i k u) (F.τ (tag k u)) - F.d.X v (F.τ (tag k u)))
    (hend : Entered (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
      (waveInside (fun v : S => F.d.X v) H j.val F.a.X) (tag k u) H) :
    F.τ (tag k u) < firstEntry H (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
      (waveInside (fun v : S => F.d.X v) H j.val F.a.X) (tag k u) := by
  have ht := (ha.mesh.target (tag k u) ((hi.covers _).mpr ⟨k,u,rfl⟩)).1
  have hx := ((F.fixed z hi.initial hz).1 (tag k u)).trans (ha.site k u)
  have he := wave_entry_system (D := fun v : S => F.d.X v) (K := fun v : S => F.d.A v)
    (j := j.val) (ht.1.trans ht.2) hc ha.mesh.small.1 (fun v => F.d.lip v)
    (fun v => (ha.mesh.right v).1) F.a.lip (fun l => (ha.mesh.left l).1)
  exact he.before_entry (i := ⟨i k u,hp.principal k u⟩) (k := k.val) ha.mesh.small.1
    (hp.fine j) hkj (hp.start k u) ht (ha.hit k u) hx hsep hend

/-- The half-gap is needed only at the time being tested. -/
theorem AllPass.overlap_before_entry (ha : AllPass γ J tag W F r i y O φ)
    (hi : F.Seeded J z tag) (hz : F.update J c b = z)
    (hp : PrincipalTable F i S) (hc : IsCutProfile H₀)
    {k j : Fin (n+1)} (hkj : k < j) (u : Fin (10*N))
    {s x : ℝ} (hs : s ∈ Icc 0 H)
    (hn : F.a.φ (tag k u) (x - F.a.X (tag k u) s) *
      F.d.φ (i k u) (x - F.d.X (i k u) s) ≠ 0)
    (hsep : ∀ v : S, F.d.X v 0 ≤ F.d.X (i k u) 0 →
      (F.d.X (i k u) 0 - F.d.X v 0)/2 ≤ F.d.X (i k u) s - F.d.X v s)
    (hend : Entered (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
      (waveInside (fun v : S => F.d.X v) H j.val F.a.X) (tag k u) H) :
    s < firstEntry H (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
      (waveInside (fun v : S => F.d.X v) H j.val F.a.X) (tag k u) := by
  have ht := (ha.mesh.target (tag k u) ((hi.covers _).mpr ⟨k,u,rfl⟩)).1
  have hx := ((F.fixed z hi.initial hz).1 (tag k u)).trans (ha.site k u)
  have he := wave_entry_system (D := fun v : S => F.d.X v) (K := fun v : S => F.d.A v)
    (j := j.val) (ht.1.trans ht.2) hc ha.mesh.small.1 (fun v => F.d.lip v)
    (fun v => (ha.mesh.right v).1) F.a.lip (fun l => (ha.mesh.left l).1)
  have hw := ha.mesh.small
  rw [(ha.mesh.left _).2,(ha.mesh.right _).2] at hn
  have hl := (principal_overlap_cell ha.mesh.kernel hw.1 (by linarith [hw.2])
    (F.a.lip _) (F.d.lip _) (ha.mesh.left _).1 (ha.mesh.right _).1 ht hx (ha.hit k u) hs hn).1
  have hpow : meshWidth 0 N ^ 5 ≤ meshWidth 0 N / 2 := by
    apply (pow_le_pow_of_le_one hw.1.le (by linarith [hw.2] : meshWidth 0 N ≤ 1)
      (by decide : 2 ≤ 5)).trans
    nlinarith [hw.1,hw.2]
  have near (Y : ℝ) (h : leafShape φ (meshWidth 0 N ^ 5) (x-Y) ≠ 0) :
      |Y-meshCenter N u| ≤ meshWidth 0 N := by
    have hY : |x-Y| < meshWidth 0 N ^ 5 :=
      lt_of_not_ge fun hg => h (leafShape_zero ha.mesh.kernel (pow_pos hw.1 5) hg)
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hl,abs_lt.mp hY,hpow]
  exact he.before_entry_of_near (i := ⟨i k u,hp.principal k u⟩) (k := k.val)
    (hp.fine j) hkj (hp.start k u) hs (near _ (right_ne_zero_of_mul hn))
    (near _ (left_ne_zero_of_mul hn)) hsep hend

end Glass
