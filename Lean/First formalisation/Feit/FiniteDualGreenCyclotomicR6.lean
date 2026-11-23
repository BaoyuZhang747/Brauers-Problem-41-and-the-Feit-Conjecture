import Feit.FiniteTorusCyclotomicSchurR6
import Feit.FiniteDualGreenCoordinatesR3

/-! Exact Qab models of the preserved full-dual Green numerators and
Hall--Littlewood coordinates. Both embeddings are actual maps out of Qab;
no automorphism of C and no character covariance premise is used. -/

noncomputable section
namespace Feit.FiniteDualGreenCyclotomicR6
open FiniteTorusDualLabelsR3 FiniteTorusCyclotomicLabelsR6
open FiniteTorusCyclotomicPowersR6 FiniteTorusCyclotomicSchurR6
open FiniteTorusCharacterFourierR3 FiniteDualOrbitPowersR3
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 FiniteFrobeniusPowerTransformR3
open MultialphabetSymmetricCoordinatesR3 MultialphabetSymmetricBaseChangeR3
open FinitePrimaryBasisIndicesR3 FiniteGreenMatrixValuesR3

section Space
variable {O : Type*} [Fintype O] [DecidableEq O] (d : O → ℕ) (n N : ℕ)

def spaceOfMap (p : MvPolynomial (O × Fin n) cyclotomicClosure)
    (v : space ℂ d n N) (hp : MvPolynomial.map inclusion.toRingHom p = v.val) :
    space cyclotomicClosure d n N :=
  ⟨p, by
    constructor
    · intro a ha
      apply v.property.1
      intro hz
      apply ha
      apply inclusion.injective
      rw [map_zero]
      calc
        inclusion (p.coeff a) = v.val.coeff a := by
          rw [← hp, MvPolynomial.coeff_map]
          rfl
        _ = 0 := hz
    · intro e
      apply MvPolynomial.ext
      intro a
      apply inclusion.injective
      have he : MvPolynomial.map inclusion.toRingHom
          (MvPolynomial.rename (FiniteGreenAlphabetR3.alphabetPermutation n e) p) =
          MvPolynomial.map inclusion.toRingHom p := by
        rw [MvPolynomial.map_rename, hp, v.property.2 e]
      simpa only [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff a) he⟩

theorem map_spaceOfMap (p : MvPolynomial (O × Fin n) cyclotomicClosure)
    (v : space ℂ d n N) (hp : MvPolynomial.map inclusion.toRingHom p = v.val) :
    mapCoefficients inclusion.toRingHom (spaceOfMap d n N p v hp) = v :=
  Subtype.ext hp
end Space

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

local instance : DecidableEq (LinearOrbits F L n) := Classical.decEq _
local instance : DecidableEq (UnitaryOrbits F L n) := Classical.decEq _

def linearExpression (lam : LinearLabels F L n) :
    MvPolynomial (LinearOrbits F L n × Fin n) cyclotomicClosure :=
  product L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x) (linear_power_conditions F)
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype)
    (commonLevel n) (commonLevel_pos n) n YoungDiagram.transpose lam

theorem map_linearExpression (lam : LinearLabels F L n) :
    MvPolynomial.map inclusion.toRingHom (linearExpression F L n lam) =
      FiniteDualSchurPolynomialsR3.linearExpression F L n lam :=
  map_product L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x) (linear_power_conditions F)
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype)
    (commonLevel n) (commonLevel_pos n) n YoungDiagram.transpose lam

theorem embedding_linearExpression (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (lam : LinearLabels F L n) :
    MvPolynomial.map (embedding σ).toRingHom (linearExpression F L n lam) =
      FiniteDualSchurPolynomialsR3.linearExpression F L n (linearLabels F L n σ lam) :=
  embedding_product L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x) (linear_power_conditions F)
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype)
    (commonLevel n) (commonLevel_pos n) n σ YoungDiagram.transpose lam

def linearVector (lam : LinearLabels F L n) :
    space cyclotomicClosure (linearDegree F L (n := n)) n n :=
  spaceOfMap _ n n (linearExpression F L n lam)
    (FiniteDualSchurPolynomialsR3.linearVector F L n lam) (map_linearExpression F L n lam)

theorem map_linearVector (lam : LinearLabels F L n) :
    mapCoefficients inclusion.toRingHom (linearVector F L n lam) =
      FiniteDualSchurPolynomialsR3.linearVector F L n lam :=
  map_spaceOfMap _ n n _ _ _

theorem embedding_linearVector (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (lam : LinearLabels F L n) :
    mapCoefficients (embedding σ).toRingHom (linearVector F L n lam) =
      FiniteDualSchurPolynomialsR3.linearVector F L n (linearLabels F L n σ lam) :=
  Subtype.ext (embedding_linearExpression F L n σ lam)

def unitaryExpression (lam : UnitaryLabels F L n) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) cyclotomicClosure :=
  signedProduct L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_apply F L) (unitary_power_conditions F)
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype)
    (commonLevel n) (commonLevel_pos n) n YoungDiagram.transpose lam

theorem map_unitaryExpression (lam : UnitaryLabels F L n) :
    MvPolynomial.map inclusion.toRingHom (unitaryExpression F L n lam) =
      FiniteDualSchurPolynomialsR3.unitaryExpression F L n lam :=
  map_signedProduct L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_apply F L) (unitary_power_conditions F)
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype)
    (commonLevel n) (commonLevel_pos n) n YoungDiagram.transpose lam

theorem embedding_unitaryExpression (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (lam : UnitaryLabels F L n) :
    MvPolynomial.map (embedding σ).toRingHom (unitaryExpression F L n lam) =
      FiniteDualSchurPolynomialsR3.unitaryExpression F L n (unitaryLabels F L n σ lam) :=
  embedding_signedProduct L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_apply F L) (unitary_power_conditions F)
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype)
    (commonLevel n) (commonLevel_pos n) n σ YoungDiagram.transpose lam

def unitaryVector (lam : UnitaryLabels F L n) :
    space cyclotomicClosure (unitaryDegree F L (n := n)) n n :=
  spaceOfMap _ n n (unitaryExpression F L n lam)
    (FiniteDualSchurPolynomialsR3.unitaryVector F L n lam) (map_unitaryExpression F L n lam)

theorem map_unitaryVector (lam : UnitaryLabels F L n) :
    mapCoefficients inclusion.toRingHom (unitaryVector F L n lam) =
      FiniteDualSchurPolynomialsR3.unitaryVector F L n lam :=
  map_spaceOfMap _ n n _ _ _

theorem embedding_unitaryVector (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (lam : UnitaryLabels F L n) :
    mapCoefficients (embedding σ).toRingHom (unitaryVector F L n lam) =
      FiniteDualSchurPolynomialsR3.unitaryVector F L n (unitaryLabels F L n σ lam) :=
  Subtype.ext (embedding_unitaryExpression F L n σ lam)

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

def linearCoordinate (lam : LinearLabels F L n)
    (i : Index (linearDegree F L (n := n)) n) : cyclotomicClosure :=
  (FiniteGreenCoefficientExtensionR3.characteristicBasis h hb (linearDegree F L (n := n)) n
    (fun o => (linearDegree_bounds F L o).1) (Nat.card F) (fieldCard_ne_zero F)
    cyclotomicClosure).repr (linearVector F L n lam) i

theorem linearCoordinate_coe (lam : LinearLabels F L n)
    (i : Index (linearDegree F L (n := n)) n) :
    (linearCoordinate F L n h hb lam i : ℂ) =
      FiniteDualGreenCoordinatesR3.linearCoordinate h hb F L n lam i := by
  have he := FiniteGreenCoefficientExtensionR3.coefficients_algebraMap h hb (linearDegree F L (n := n)) n
    (fun o => (linearDegree_bounds F L o).1) (Nat.card F) (fieldCard_ne_zero F)
    cyclotomicClosure inclusion (linearVector F L n lam) i
  rw [map_linearVector] at he
  exact he.symm

theorem linearCoordinate_galois (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (lam : LinearLabels F L n) (i : Index (linearDegree F L (n := n)) n) :
    FiniteDualGreenCoordinatesR3.linearCoordinate h hb F L n (linearLabels F L n σ lam) i =
      (σ (linearCoordinate F L n h hb lam i) : ℂ) := by
  have he := FiniteGreenCoefficientExtensionR3.coefficients_algebraMap h hb (linearDegree F L (n := n)) n
    (fun o => (linearDegree_bounds F L o).1) (Nat.card F) (fieldCard_ne_zero F)
    cyclotomicClosure (embedding σ) (linearVector F L n lam) i
  rw [embedding_linearVector] at he
  exact he

theorem linearCoordinate_action (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (lam : LinearLabels F L n) (i : Index (linearDegree F L (n := n)) n)
    (z : cyclotomicClosure)
    (hz : (z : ℂ) = FiniteDualGreenCoordinatesR3.linearCoordinate h hb F L n lam i) :
    FiniteDualGreenCoordinatesR3.linearCoordinate h hb F L n (linearLabels F L n σ lam) i =
      (σ z : ℂ) := by
  have he : linearCoordinate F L n h hb lam i = z :=
    Subtype.ext ((linearCoordinate_coe F L n h hb lam i).trans hz.symm)
  rw [linearCoordinate_galois, he]

def unitaryCoordinate (lam : UnitaryLabels F L n)
    (i : Index (unitaryDegree F L (n := n)) n) : cyclotomicClosure :=
  (FiniteGreenCoefficientExtensionR3.characteristicBasis h hb (unitaryDegree F L (n := n)) n
    (fun o => (unitaryDegree_bounds F L o).1) (-(Nat.card F : ℚ)) (neg_ne_zero.mpr (fieldCard_ne_zero F))
    cyclotomicClosure).repr (unitaryVector F L n lam) i

theorem unitaryCoordinate_coe (lam : UnitaryLabels F L n)
    (i : Index (unitaryDegree F L (n := n)) n) :
    (unitaryCoordinate F L n h hb lam i : ℂ) =
      FiniteDualGreenCoordinatesR3.unitaryCoordinate h hb F L n lam i := by
  have he := FiniteGreenCoefficientExtensionR3.coefficients_algebraMap h hb (unitaryDegree F L (n := n)) n
    (fun o => (unitaryDegree_bounds F L o).1) (-(Nat.card F : ℚ)) (neg_ne_zero.mpr (fieldCard_ne_zero F))
    cyclotomicClosure inclusion (unitaryVector F L n lam) i
  rw [map_unitaryVector] at he
  exact he.symm

theorem unitaryCoordinate_galois (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (lam : UnitaryLabels F L n) (i : Index (unitaryDegree F L (n := n)) n) :
    FiniteDualGreenCoordinatesR3.unitaryCoordinate h hb F L n (unitaryLabels F L n σ lam) i =
      (σ (unitaryCoordinate F L n h hb lam i) : ℂ) := by
  have he := FiniteGreenCoefficientExtensionR3.coefficients_algebraMap h hb (unitaryDegree F L (n := n)) n
    (fun o => (unitaryDegree_bounds F L o).1) (-(Nat.card F : ℚ)) (neg_ne_zero.mpr (fieldCard_ne_zero F))
    cyclotomicClosure (embedding σ) (unitaryVector F L n lam) i
  rw [embedding_unitaryVector] at he
  exact he

theorem unitaryCoordinate_action (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (lam : UnitaryLabels F L n) (i : Index (unitaryDegree F L (n := n)) n)
    (z : cyclotomicClosure)
    (hz : (z : ℂ) = FiniteDualGreenCoordinatesR3.unitaryCoordinate h hb F L n lam i) :
    FiniteDualGreenCoordinatesR3.unitaryCoordinate h hb F L n (unitaryLabels F L n σ lam) i =
      (σ z : ℂ) := by
  have he : unitaryCoordinate F L n h hb lam i = z :=
    Subtype.ext ((unitaryCoordinate_coe F L n h hb lam i).trans hz.symm)
  rw [unitaryCoordinate_galois, he]

end Feit.FiniteDualGreenCyclotomicR6
