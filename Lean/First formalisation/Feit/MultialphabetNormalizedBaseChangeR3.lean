import Feit.MultialphabetHallLittlewoodBaseChangeR3
import Feit.CharacteristicBasisNormalizationR3
import Feit.PartitionShapeEquivalenceR3

/-! The normalized characteristic-map basis over actual complex,
cyclotomic, or other rational coefficient rings. It is obtained by the
already proved integral Hall--Littlewood specialization and by mapping the
actual rational normalizing units. All coefficient maps and coordinates are
literal. This is algebraic base change, not a character comparison. -/

noncomputable section
open scoped BigOperators
namespace Feit.MultialphabetNormalizedBaseChangeR3
open MvPolynomial MultialphabetHallLittlewoodBasisR3
open MultialphabetSymmetricCoordinatesR3 MultialphabetSymmetricBaseChangeR3
open CharacteristicBasisNormalizationR3

variable {O R S : Type*} [Fintype O] [DecidableEq O] [CommRing R] [CommRing S]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (f : ℚ →+* R) (w : O → ℕ) (n N : ℕ) (hw : ∀ o, 0 < w o)
  (Q : ℚ) (hQ : Q ≠ 0)

def labels (i : Index w n N) (o : O) : YoungDiagram :=
  PartitionShapeEquivalenceR3.diagram (i.2 o)

/-- The actual local integral parameter evaluated rationally, then mapped
to the target ring; the sign of Q is retained. -/
def orbitBasis : Module.Basis (Index w n N) R (space R w n N) :=
  basis h hb R (fun o => f.comp
    (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q ^ w o)⁻¹)) w n N hw

/-- A genuine basis, normalized by mapped units rather than by a new
linear-independence premise. -/
def normalizedBasis : Module.Basis (Index w n N) R (space R w n N) :=
  (orbitBasis h hb f w n N hw Q).unitsSMul (fun i =>
    Units.map f.toMonoidHom (normalizingUnit w Q hQ (labels w n N i)))

theorem normalizedBasis_apply (i : Index w n N) :
    normalizedBasis h hb f w n N hw Q hQ i =
      f (normalizingScalar w Q (labels w n N i)) • orbitBasis h hb f w n N hw Q i := by
  rw [normalizedBasis, Module.Basis.unitsSMul_apply]
  rfl

theorem normalizedBasis_val (i : Index w n N) :
    (normalizedBasis h hb f w n N hw Q hQ i).val =
      f (normalizingScalar w Q (labels w n N i)) •
        ∏ o, rename (fun j => (o,j))
          (MvPolynomial.map (f.comp
            (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q ^ w o)⁻¹))
            (HallLittlewoodIntegralBasisInputR3.polynomial h (i.2 o))) := by
  rw [normalizedBasis_apply]
  change _ • (orbitBasis h hb f w n N hw Q i).val = _
  rw [orbitBasis, basis_val]
  rfl

theorem normalizedBasis_repr (p : space R w n N) (i : Index w n N) :
    (normalizedBasis h hb f w n N hw Q hQ).repr p i =
      f (Q ^ weightedStatistic w (labels w n N i)) *
        (orbitBasis h hb f w n N hw Q).repr p i := by
  rw [normalizedBasis, Module.Basis.repr_unitsSMul]
  have he : (↑((Units.map f.toMonoidHom
      (normalizingUnit w Q hQ (labels w n N i)))⁻¹) : R) =
      f (Q ^ weightedStatistic w (labels w n N i)) := by
    change f ((normalizingScalar w Q (labels w n N i))⁻¹) = _
    rw [normalizingScalar_inv]
  exact congrArg (fun c => c * (orbitBasis h hb f w n N hw Q).repr p i) he

theorem rational_orbitBasis :
    orbitBasis h hb (RingHom.id ℚ) w n N hw Q =
      MultialphabetHallLittlewoodBasisR3.orbitBasis h hb w n N hw Q := by
  simp only [orbitBasis, MultialphabetHallLittlewoodBasisR3.orbitBasis,
    rationalBasis, RingHom.id_comp]

theorem rational_normalizedBasis :
    normalizedBasis h hb (RingHom.id ℚ) w n N hw Q hQ =
      CharacteristicBasisNormalizationR3.normalizedBasis w Q hQ (labels w n N)
        (MultialphabetHallLittlewoodBasisR3.orbitBasis h hb w n N hw Q) := by
  unfold normalizedBasis CharacteristicBasisNormalizationR3.normalizedBasis
  rw [rational_orbitBasis]
  rfl

@[simp] theorem map_orbitBasis (φ : R →+* S) (i : Index w n N) :
    mapCoefficients φ (orbitBasis h hb f w n N hw Q i) =
      orbitBasis h hb (φ.comp f) w n N hw Q i := by
  exact MultialphabetHallLittlewoodBaseChangeR3.map_basis h hb _ φ w n N hw i

@[simp] theorem map_normalizedBasis (φ : R →+* S) (i : Index w n N) :
    mapCoefficients φ (normalizedBasis h hb f w n N hw Q hQ i) =
      normalizedBasis h hb (φ.comp f) w n N hw Q hQ i := by
  rw [normalizedBasis_apply, mapCoefficients_smul, map_orbitBasis, normalizedBasis_apply]
  rfl

theorem mapped_expansion (φ : R →+* S) (p : space R w n N) :
    ∑ i : Index w n N, φ ((normalizedBasis h hb f w n N hw Q hQ).repr p i) •
      normalizedBasis h hb (φ.comp f) w n N hw Q hQ i = mapCoefficients φ p := by
  have he := congrArg (mapCoefficients φ)
    ((normalizedBasis h hb f w n N hw Q hQ).sum_repr p)
  simpa only [mapCoefficients_sum, mapCoefficients_smul, map_normalizedBasis] using he

@[simp] theorem coefficients_map (φ : R →+* S) (p : space R w n N)
    (i : Index w n N) :
    (normalizedBasis h hb (φ.comp f) w n N hw Q hQ).repr (mapCoefficients φ p) i =
      φ ((normalizedBasis h hb f w n N hw Q hQ).repr p i) := by
  rw [← mapped_expansion h hb f w n N hw Q hQ φ p]
  exact congrFun ((normalizedBasis h hb (φ.comp f) w n N hw Q hQ).repr_sum_self _) i

end Feit.MultialphabetNormalizedBaseChangeR3
