import Feit.GeometricSourceTorusTermsR6
import Feit.SourceScalarDualOrbitsR5

/-! Actual scalar factors of every source torus profile, with the SAME psi.
The scalar is constructed at its genuine minimal dual degree, then included
to the actual cycle degree. Norm adjointness proves the original factor
character. Its common-level scalar orbit is proved to be the original dual
orbit, so no arbitrary scalar/character matching is supplied.
Finite matrix-embedding and toral DL-column comparisons remain separate. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceScalarFactorsR7
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusMinimalCharacterR3 ScalarTorusNormDivisorsR3
open GeometricSourceTorusTermsR6 SourceScalarDeterminantBridgeR5
open SourceScalarDualOrbitsR5 BoundedPermutationOrbitsR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (hpower : ∀ r : ℕ, 0 < r → Q ^ r ≠ 1 ∧ Q ^ r ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ) [Finite (fixedTorus φ m)]

def minimalScalar (o : BoundedDualOrbits φ m ℂ n) :
    fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o) :=
  (dualCharacter F L p ψ φ Q hφ hQ _ (degree_bounds φ m ℂ n o).1).symm
    (minimalCharacter L φ Q hφ hpower m hm n o)

theorem minimalScalar_character (o : BoundedDualOrbits φ m ℂ n) :
    dualCharacter F L p ψ φ Q hφ hQ _ (degree_bounds φ m ℂ n o).1
      (minimalScalar F L p ψ φ Q hφ hQ hpower m hm n o) =
        minimalCharacter L φ Q hφ hpower m hm n o := MulEquiv.apply_symm_apply _ _

def commonScalar (o : BoundedDualOrbits φ m ℂ n) : fixedTorus φ m :=
  DivisorTorusPairingR4.inclusion φ _ m (degree_dvd_level φ m ℂ n o)
    (minimalScalar F L p ψ φ Q hφ hQ hpower m hm n o)

theorem commonScalar_character (o : BoundedDualOrbits φ m ℂ n) :
    dualCharacter F L p ψ φ Q hφ hQ m hm
      (commonScalar F L p ψ φ Q hφ hQ hpower m hm n o) = representative φ m n o := by
  unfold commonScalar
  change SourceScalarTorusPairingR4.pairing L p
    (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ m hm _ = _
  rw [SourceScalarTorusPairingR4.norm_compat L p
    (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ
    m _ hm (degree_bounds φ m ℂ n o).1 (degree_dvd_level φ m ℂ n o)]
  change inflateTo φ m _ (degree_dvd_level φ m ℂ n o)
    (dualCharacter F L p ψ φ Q hφ hQ _ (degree_bounds φ m ℂ n o).1
      (minimalScalar F L p ψ φ Q hφ hQ hpower m hm n o)) = _
  rw [minimalScalar_character, minimalCharacter_inflate]

theorem commonScalar_orbit (o : BoundedDualOrbits φ m ℂ n) :
    scalarOrbitEquiv F L p ψ φ Q hφ hQ m hm
      (Quotient.mk _ (commonScalar F L p ψ φ Q hφ hQ hpower m hm n o)) = o.val := by
  change Quotient.mk _ (dualCharacter F L p ψ φ Q hφ hQ m hm
    (commonScalar F L p ψ φ Q hφ hQ hpower m hm n o)) = _
  rw [commonScalar_character]
  exact representative_orbit φ m n o

theorem commonScalar_period (o : BoundedDualOrbits φ m ℂ n) :
    Function.minimalPeriod (torusAutomorphism φ m)
      (commonScalar F L p ψ φ Q hφ hQ hpower m hm n o) =
        FiniteTorusDualLabelsR3.degree φ m ℂ n o := by
  rw [← dualCharacter_minimalPeriod F L p ψ φ Q hφ hQ m hm,
    commonScalar_character, FiniteTorusMinimalCharacterR3.representative_degree]

def factorScalar (mu : Labels φ m ℂ n) (c : Cycle φ m n mu) :
    fixedTorus φ (cycleDegree φ m n mu c) :=
  DivisorTorusPairingR4.inclusion φ _ _
    (dvd_mul_right (FiniteTorusDualLabelsR3.degree φ m ℂ n c.1)
      (cycleLength φ m n mu c))
    (minimalScalar F L p ψ φ Q hφ hQ hpower m hm n c.1)

theorem factorScalar_character (mu : Labels φ m ℂ n) (c : Cycle φ m n mu) :
    dualCharacter F L p ψ φ Q hφ hQ (cycleDegree φ m n mu c)
      (cycleDegree_pos φ m n mu c) (factorScalar F L p ψ φ Q hφ hQ hpower m hm n mu c) =
        factorCharacter L φ Q hφ hpower m hm n mu c := by
  unfold factorScalar
  have hpos : 0 < FiniteTorusDualLabelsR3.degree φ m ℂ n c.1 *
      cycleLength φ m n mu c := cycleDegree_pos φ m n mu c
  change SourceScalarTorusPairingR4.pairing L p
    (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ
    (FiniteTorusDualLabelsR3.degree φ m ℂ n c.1 * cycleLength φ m n mu c) hpos _ = _
  rw [SourceScalarTorusPairingR4.norm_compat L p
    (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ
    (FiniteTorusDualLabelsR3.degree φ m ℂ n c.1 * cycleLength φ m n mu c)
    (FiniteTorusDualLabelsR3.degree φ m ℂ n c.1) hpos (degree_bounds φ m ℂ n c.1).1
    (dvd_mul_right _ (cycleLength φ m n mu c))]
  change (dualCharacter F L p ψ φ Q hφ hQ _ (degree_bounds φ m ℂ n c.1).1
      (minimalScalar F L p ψ φ Q hφ hQ hpower m hm n c.1)).comp
    (normTo φ (_ * cycleLength φ m n mu c) _ (dvd_mul_right _ _)) = _
  rw [minimalScalar_character, normTo_mul φ _ _ (degree_bounds φ m ℂ n c.1).1]
  rfl

theorem torusCharacter_pairings (mu : Labels φ m ℂ n) (x : Torus φ m n mu) :
    torusCharacter L φ Q hφ hpower m hm n mu x =
      ∏ c : Cycle φ m n mu, dualCharacter F L p ψ φ Q hφ hQ
        (cycleDegree φ m n mu c) (cycleDegree_pos φ m n mu c)
        (factorScalar F L p ψ φ Q hφ hQ hpower m hm n mu c) (x c) := by
  change (∏ c : Cycle φ m n mu, factorCharacter L φ Q hφ hpower m hm n mu c (x c)) = _
  apply Finset.prod_congr rfl
  intro c _
  exact congrArg (fun χ => χ (x c))
    (factorScalar_character F L p ψ φ Q hφ hQ hpower m hm n mu c).symm

end Feit.GeometricSourceScalarFactorsR7
