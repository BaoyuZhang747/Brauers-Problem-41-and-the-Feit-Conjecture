import Feit.SourceFiniteFieldConventionR5
import Feit.FiniteTorusDeterminantOrbitsR5

/-! The fixed source psi joins actual scalar multiplication to the genuine
degree-one norm twist on finite torus characters and their forward
Frobenius orbits. All pairings use the signed source-defined generators.
This is a finite scalar/character bridge, not an ambient semisimple-label
classification or a matrix-character comparison input. -/

noncomputable section
namespace Feit.SourceScalarDeterminantBridgeR5
open Function FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open ScalarTorusNormDivisorsR3 SourceFiniteFieldConventionR5

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)

def dualCharacter (d : ℕ) (hd : 0 < d) : fixedTorus φ d ≃* Characters φ d ℂ :=
  SourceScalarTorusPairingR4.pairing L p (torsionConvention F L p ψ) φ Q hφ hQ d hd

theorem dualCharacter_mul_scalar (d : ℕ) (hd : 0 < d)
    (c : fixedTorus φ 1) (s : fixedTorus φ d) :
    dualCharacter F L p ψ φ Q hφ hQ d hd
      (DivisorTorusPairingR4.inclusion φ 1 d (one_dvd d) c * s) =
      FiniteTorusDeterminantActionR5.twist φ d ℂ
        (dualCharacter F L p ψ φ Q hφ hQ 1 Nat.one_pos c)
        (dualCharacter F L p ψ φ Q hφ hQ d hd s) := by
  change SourceScalarTorusPairingR4.pairing L p (torsionConvention F L p ψ)
      φ Q hφ hQ d hd (_ * _) =
    ((SourceScalarTorusPairingR4.pairing L p (torsionConvention F L p ψ)
      φ Q hφ hQ 1 Nat.one_pos c).comp (normTo φ d 1 (one_dvd d))) * _
  rw [map_mul, SourceScalarTorusPairingR4.norm_compat L p
    (torsionConvention F L p ψ) φ Q hφ hQ d 1 hd Nat.one_pos (one_dvd d) c]
  rfl

theorem dualCharacter_mul_scalar_apply (d : ℕ) (hd : 0 < d)
    (c : fixedTorus φ 1) (s x : fixedTorus φ d) :
    dualCharacter F L p ψ φ Q hφ hQ d hd
      (DivisorTorusPairingR4.inclusion φ 1 d (one_dvd d) c * s) x =
    dualCharacter F L p ψ φ Q hφ hQ 1 Nat.one_pos c (normTo φ d 1 (one_dvd d) x) *
      dualCharacter F L p ψ φ Q hφ hQ d hd s x := by
  rw [dualCharacter_mul_scalar, FiniteTorusDeterminantActionR5.twist_apply]

include hφ in
theorem torusAutomorphism_eq_zpow (d : ℕ) (x : fixedTorus φ d) :
    torusAutomorphism φ d x = x ^ Q := Subtype.ext (hφ x.val)

/-- The source pairing intertwines actual forward Frobenius with forward
pullback on the genuine character group. The signed Q is unchanged. -/
theorem dualCharacter_frobenius (d : ℕ) (hd : 0 < d) (s : fixedTorus φ d) :
    dualCharacter F L p ψ φ Q hφ hQ d hd (torusAutomorphism φ d s) =
      characterFrobenius φ d ℂ (dualCharacter F L p ψ φ Q hφ hQ d hd s) := by
  apply MonoidHom.ext
  intro x
  rw [torusAutomorphism_eq_zpow L φ Q hφ d s, map_zpow]
  rw [MonoidHom.zpow_apply, characterFrobenius_apply,
    torusAutomorphism_eq_zpow L φ Q hφ d x, map_zpow]

def sourceOrbit (d : ℕ) (hd : 0 < d) (s : fixedTorus φ d) : DualOrbits φ d ℂ :=
  Quotient.mk _ (dualCharacter F L p ψ φ Q hφ hQ d hd s)

theorem sourceOrbit_frobenius (d : ℕ) (hd : 0 < d) (s : fixedTorus φ d) :
    sourceOrbit F L p ψ φ Q hφ hQ d hd (torusAutomorphism φ d s) =
      sourceOrbit F L p ψ φ Q hφ hQ d hd s := by
  unfold sourceOrbit
  rw [dualCharacter_frobenius]
  apply Quotient.sound
  exact (show Equiv.Perm.SameCycle (characterFrobenius φ d ℂ).toEquiv
    (dualCharacter F L p ψ φ Q hφ hQ d hd s)
    (characterFrobenius φ d ℂ (dualCharacter F L p ψ φ Q hφ hQ d hd s)) from
      ⟨1, by simp⟩).symm

theorem sourceOrbit_sameCycle (d : ℕ) (hd : 0 < d) {s t : fixedTorus φ d}
    (hst : Equiv.Perm.SameCycle (torusAutomorphism φ d).toEquiv s t) :
    sourceOrbit F L p ψ φ Q hφ hQ d hd s =
      sourceOrbit F L p ψ φ Q hφ hQ d hd t :=
  invariant_sameCycle (torusAutomorphism φ d).toEquiv
    (sourceOrbit F L p ψ φ Q hφ hQ d hd)
    (sourceOrbit_frobenius F L p ψ φ Q hφ hQ d hd) hst

def scalarOrbitMap (d : ℕ) (hd : 0 < d) :
    BoundedPermutationOrbitsR3.Orbits (torusAutomorphism φ d).toEquiv → DualOrbits φ d ℂ :=
  Quotient.lift (sourceOrbit F L p ψ φ Q hφ hQ d hd)
    (fun _ _ h => sourceOrbit_sameCycle F L p ψ φ Q hφ hQ d hd h)

theorem sourceOrbit_mul_scalar (d : ℕ) (hd : 0 < d)
    (c : fixedTorus φ 1) (s : fixedTorus φ d) :
    sourceOrbit F L p ψ φ Q hφ hQ d hd
      (DivisorTorusPairingR4.inclusion φ 1 d (one_dvd d) c * s) =
    FiniteTorusDeterminantOrbitsR5.orbitMap φ d ℂ
      (dualCharacter F L p ψ φ Q hφ hQ 1 Nat.one_pos c)
      (sourceOrbit F L p ψ φ Q hφ hQ d hd s) := by
  unfold sourceOrbit
  rw [FiniteTorusDeterminantOrbitsR5.orbitMap_mk, dualCharacter_mul_scalar]

end Feit.SourceScalarDeterminantBridgeR5
