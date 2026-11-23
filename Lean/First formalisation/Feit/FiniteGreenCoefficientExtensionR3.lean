import Feit.MultialphabetNormalizedBaseChangeR3
import Feit.FiniteGreenValueCoordinatesR3

/-! Exact coefficient extensions of the frozen rational characteristic-map
basis. The new basis is available for arbitrary polynomials in the actual
target weighted symmetric space, including nontrivial torus Fourier
polynomials. Rational vectors and all algebra maps retain their exact
coordinates. No character-value comparison or new published input occurs. -/

noncomputable section
namespace Feit.FiniteGreenCoefficientExtensionR3
open MultialphabetSymmetricCoordinatesR3 MultialphabetSymmetricBaseChangeR3
open MultialphabetNormalizedBaseChangeR3 FinitePrimaryBasisIndicesR3
open PartitionJordanStringsR3

variable {O : Type*} [Fintype O] [DecidableEq O]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (d : O → ℕ) (n : ℕ) (hd : ∀ o, 0 < d o) (Q : ℚ) (hQ : Q ≠ 0)

theorem rational_basis :
    normalizedBasis h hb (RingHom.id ℚ) d n n hd Q hQ =
      FiniteGreenValueCoordinatesR3.characteristicBasis h hb d n hd Q hQ :=
  rational_normalizedBasis h hb d n n hd Q hQ

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The actual target-coefficient characteristic-map basis. -/
def characteristicBasis : Module.Basis (Index d n) R (space R d n n) :=
  normalizedBasis h hb (algebraMap ℚ R) d n n hd Q hQ

theorem characteristicBasis_val (i : Index d n) :
    (characteristicBasis h hb d n hd Q hQ R i).val =
      MvPolynomial.map (algebraMap ℚ R)
        (FiniteGreenValueCoordinatesR3.characteristicBasis h hb d n hd Q hQ i).val := by
  have he := map_normalizedBasis h hb (RingHom.id ℚ) d n n hd Q hQ (algebraMap ℚ R) i
  rw [rational_basis, RingHom.comp_id] at he
  exact (congrArg Subtype.val he).symm

theorem coefficients_rational (p : space ℚ d n n) (i : Index d n) :
    (characteristicBasis h hb d n hd Q hQ R).repr
        (mapCoefficients (algebraMap ℚ R) p) i =
      algebraMap ℚ R
        ((FiniteGreenValueCoordinatesR3.characteristicBasis h hb d n hd Q hQ).repr p i) := by
  have he := coefficients_map h hb (RingHom.id ℚ) d n n hd Q hQ (algebraMap ℚ R) p i
  rw [rational_basis, RingHom.comp_id] at he
  exact he

variable {S : Type*} [CommRing S] [Algebra ℚ S]

theorem map_characteristicBasis (φ : R →ₐ[ℚ] S) (i : Index d n) :
    mapCoefficients φ.toRingHom (characteristicBasis h hb d n hd Q hQ R i) =
      characteristicBasis h hb d n hd Q hQ S i := by
  have he := map_normalizedBasis h hb (algebraMap ℚ R) d n n hd Q hQ φ.toRingHom i
  have hc : φ.toRingHom.comp (algebraMap ℚ R) = algebraMap ℚ S := by
    ext q
    exact φ.commutes q
  rw [hc] at he
  exact he

theorem coefficients_algebraMap (φ : R →ₐ[ℚ] S) (p : space R d n n) (i : Index d n) :
    (characteristicBasis h hb d n hd Q hQ S).repr (mapCoefficients φ.toRingHom p) i =
      φ ((characteristicBasis h hb d n hd Q hQ R).repr p i) := by
  have he := coefficients_map h hb (algebraMap ℚ R) d n n hd Q hQ φ.toRingHom p i
  have hc : φ.toRingHom.comp (algebraMap ℚ R) = algebraMap ℚ S := by
    ext q
    exact φ.commutes q
  rw [hc] at he
  exact he

theorem linearCoordinate_baseChange (lam : PartitionOf n) (i : Index d n) :
    (characteristicBasis h hb d n hd Q hQ R).repr
        (mapCoefficients (algebraMap ℚ R) (FiniteGreenNumeratorVectorsR3.linearVector d n lam)) i =
      algebraMap ℚ R (FiniteGreenValueCoordinatesR3.linearCoordinate h hb d n hd Q hQ lam i) :=
  coefficients_rational h hb d n hd Q hQ R _ i

theorem unitaryCoordinate_baseChange (lam : PartitionOf n) (i : Index d n) :
    (characteristicBasis h hb d n hd Q hQ R).repr
        (mapCoefficients (algebraMap ℚ R) (FiniteGreenNumeratorVectorsR3.unitaryVector d n lam)) i =
      algebraMap ℚ R (FiniteGreenValueCoordinatesR3.unitaryCoordinate h hb d n hd Q hQ lam i) :=
  coefficients_rational h hb d n hd Q hQ R _ i

end Feit.FiniteGreenCoefficientExtensionR3
