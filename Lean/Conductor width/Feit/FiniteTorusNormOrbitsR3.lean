import Feit.FiniteTorusDualOrbitsR3
import Feit.FiniteTorusNormR3

/-! The actual norm-character pullback on genuine finite dual orbits.
Equivariance with forward Frobenius is derived from the constructed norm.
It gives representative-independent Fourier expressions on any larger
torus. If that actual norm is surjective, pullback reflects orbits and
preserves their genuine minimal-period degrees. No norm surjectivity or
duality identification is asserted for arbitrary commutative groups. -/

noncomputable section
namespace Feit.FiniteTorusNormOrbitsR3
open Function FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusNormR3 BoundedPermutationOrbitsR3

private theorem semiconj_zpow {X Y : Type*} (f : Equiv.Perm X) (g : Equiv.Perm Y)
    (k : X → Y) (h : ∀ x, k (f x) = g (k x)) (z : ℤ) (x : X) :
    k ((f ^ z) x) = (g ^ z) (k x) := by
  have hi (y : X) : k (f⁻¹ y) = g⁻¹ (k y) := by
    apply g.injective
    simpa using (h (f⁻¹ y)).symm
  have hz : ∀ y, k (((f,g)^z).1 y) = ((f,g)^z).2 (k y) := by
    apply zpow_induction_left (g := (f,g))
      (P := fun a : Equiv.Perm X × Equiv.Perm Y => ∀ y, k (a.1 y) = a.2 (k y))
    · intro y; rfl
    · intro a ha y
      exact (h (a.1 y)).trans (congrArg g (ha y))
    · intro a ha y
      exact (hi (a.1 y)).trans (congrArg (fun z : Y => g.symm z) (ha y))
  simpa using hz x

variable {T : Type*} [CommGroup T] (φ : MulAut T) (r s : ℕ)
  (R : Type*) [CommRing R]

theorem inflate_characterFrobenius (ξ : Characters φ r R) :
    inflate φ r s (characterFrobenius φ r R ξ) =
      characterFrobenius φ (r*s) R (inflate φ r s ξ) :=
  inflate_frobenius φ r s ξ

theorem inflate_zpow (z : ℤ) (ξ : Characters φ r R) :
    inflate φ r s (((characterFrobenius φ r R).toEquiv ^ z) ξ) =
      ((characterFrobenius φ (r*s) R).toEquiv ^ z) (inflate φ r s ξ) :=
  semiconj_zpow _ _ (inflate φ r s) (inflate_characterFrobenius φ r s R) z ξ

theorem inflate_sameCycle {ξ ψ : Characters φ r R}
    (h : Equiv.Perm.SameCycle (characterFrobenius φ r R).toEquiv ξ ψ) :
    Equiv.Perm.SameCycle (characterFrobenius φ (r*s) R).toEquiv
      (inflate φ r s ξ) (inflate φ r s ψ) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z, (inflate_zpow φ r s R z ξ).symm.trans (congrArg (inflate φ r s) hz)⟩

/-- The actual norm induces a map on the actual character-orbit quotients. -/
def inflateOrbit : DualOrbits φ r R → DualOrbits φ (r*s) R :=
  Quotient.map (inflate φ r s) (fun _ _ h => inflate_sameCycle φ r s R h)

@[simp] theorem inflateOrbit_mk (ξ : Characters φ r R) :
    inflateOrbit φ r s R (Quotient.mk _ ξ) = Quotient.mk _ (inflate φ r s ξ) := rfl

theorem inflate_injective (hnorm : Function.Surjective (norm φ r s)) :
    Function.Injective (inflate φ r s : Characters φ r R → Characters φ (r*s) R) := by
  intro ξ ψ he
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := hnorm x
  exact congrArg (fun χ : Characters φ (r*s) R => χ y) he

theorem inflate_sameCycle_iff (hnorm : Function.Surjective (norm φ r s))
    (ξ ψ : Characters φ r R) :
    Equiv.Perm.SameCycle (characterFrobenius φ (r*s) R).toEquiv
      (inflate φ r s ξ) (inflate φ r s ψ) ↔
      Equiv.Perm.SameCycle (characterFrobenius φ r R).toEquiv ξ ψ := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z, inflate_injective φ r s R hnorm ?_⟩
    exact (inflate_zpow φ r s R z ξ).trans hz
  · exact inflate_sameCycle φ r s R

theorem inflateOrbit_injective (hnorm : Function.Surjective (norm φ r s)) :
    Function.Injective (inflateOrbit φ r s R) := by
  intro o o'
  induction o using Quotient.inductionOn with
  | h ξ =>
    induction o' using Quotient.inductionOn with
    | h ψ =>
      intro he
      apply Quotient.sound
      exact (inflate_sameCycle_iff φ r s R hnorm ξ ψ).mp (Quotient.exact he)

theorem inflate_minimalPeriod (hnorm : Function.Surjective (norm φ r s))
    (ξ : Characters φ r R) :
    minimalPeriod (characterFrobenius φ r R) ξ =
      minimalPeriod (characterFrobenius φ (r*s) R) (inflate φ r s ξ) := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  have hf : Semiconj (inflate φ r s) (characterFrobenius φ r R)
      (characterFrobenius φ (r*s) R) := inflate_characterFrobenius φ r s R
  have hk := hf.iterate_right k ξ
  change ((characterFrobenius φ r R)^[k] ξ = ξ) ↔
    (characterFrobenius φ (r*s) R)^[k] (inflate φ r s ξ) = inflate φ r s ξ
  constructor
  · intro he
    rw [← hk, he]
  · intro he
    apply inflate_injective φ r s R hnorm
    exact hk.trans he

theorem inflateOrbit_degree (hnorm : Function.Surjective (norm φ r s))
    (o : DualOrbits φ r R) :
    dualDegree φ (r*s) R (inflateOrbit φ r s R o) = dualDegree φ r R o := by
  induction o using Quotient.inductionOn with
  | h ξ => exact (inflate_minimalPeriod φ r s R hnorm ξ).symm

variable (n : ℕ) (hrs : 0 < r*s) (hrsn : r*s ≤ n)
  [Fintype (fixedTorus φ (r*s))]

/-- The larger-level Fourier polynomial of the norm-inflated dual orbit.
This does not identify different torus-level power polynomials. -/
def normOrbitFourier (o : DualOrbits φ r R) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) R :=
  orbitFourier φ (r*s) R n hrs hrsn (inflateOrbit φ r s R o)

@[simp] theorem normOrbitFourier_mk (ξ : Characters φ r R) :
    normOrbitFourier φ r s R n hrs hrsn (Quotient.mk _ ξ) =
      fourierPower φ n (r*s) hrs hrsn (ξ.comp (norm φ r s)) := rfl

theorem inflated_fourier_sameCycle {ξ ψ : Characters φ r R}
    (h : Equiv.Perm.SameCycle (characterFrobenius φ r R).toEquiv ξ ψ) :
    fourierPower φ n (r*s) hrs hrsn (inflate φ r s ξ) =
      fourierPower φ n (r*s) hrs hrsn (inflate φ r s ψ) :=
  fourierPower_sameCycle φ (r*s) R n hrs hrsn (inflate_sameCycle φ r s R h)

end Feit.FiniteTorusNormOrbitsR3
