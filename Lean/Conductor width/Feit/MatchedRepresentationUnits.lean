import Feit.CyclotomicMatchedPairs
import Feit.AssociatedProjectivePair

/-!
# Actual matched representations as invertible coordinate matrices

The ordinary representations in `CyclotomicMatchedPairData` give genuine
homomorphisms into matrix units. Their scalar and simultaneous return equations
are derived from the existing packet, with the same scalar/quotient characters
and the same conjugating units. These supply the ordinary representation inputs
to the associated projective constructions in round08 `red:compositum`.

The conversion does not assume a projective multiplication law, a character
correspondence, or a desired character-field equality.
-/

noncomputable section
namespace Feit

/-- Coordinate matrices of a genuine group representation, with inverses
supplied by the representation of the inverse group element. -/
def representationMatrixUnits {G K : Type*} [Group G] [Field K] {d : ℕ}
    (R : Representation K G (Fin d → K)) : G →* (Matrix (Fin d) (Fin d) K)ˣ :=
  (((LinearMap.toMatrixAlgEquiv (Pi.basisFun K (Fin d))).toMonoidHom).comp R).toHomUnits

@[simp]
theorem representationMatrixUnits_val {G K : Type*} [Group G] [Field K] {d : ℕ}
    (R : Representation K G (Fin d → K)) (g : G) :
    (representationMatrixUnits R g : Matrix (Fin d) (Fin d) K) =
      LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d)) (R g) := rfl

/-- The chosen coordinate matrices are literally those in the coefficient
return clauses, not an independently equivalent matrix model. -/
theorem representationMatrixUnits_cyclotomic {G : Type*} [Group G] {d : ℕ}
    (R : Representation cyclotomicClosure G (Fin d → cyclotomicClosure)) (g : G) :
    (representationMatrixUnits R g : Matrix (Fin d) (Fin d) cyclotomicClosure) =
      cyclotomicRepresentationMatrix R g := rfl

/-- Scalar action on every vector is scalar identity in the actual coordinate
matrix homomorphism. This does not require a nonzero-dimensional matrix space. -/
theorem representationMatrixUnits_scalar {G K : Type*} [Group G] [Field K] {d : ℕ}
    (R : Representation K G (Fin d → K)) (g : G) (a : K)
    (hscalar : ∀ v : Fin d → K, R g v = a • v) :
    (representationMatrixUnits R g : Matrix (Fin d) (Fin d) K) =
      a • (1 : Matrix (Fin d) (Fin d) K) := by
  have hlinear : R g = a • (1 : Module.End K (Fin d → K)) := by
    apply LinearMap.ext
    intro v
    simpa using hscalar v
  change LinearMap.toMatrixAlgEquiv (Pi.basisFun K (Fin d)) (R g) = _
  rw [hlinear]
  simp

namespace CyclotomicCommonReturn

variable {Ω : Type*} [Group Ω] {N H : Subgroup Ω} [N.Normal] {r s : ℕ}
  {R : Representation cyclotomicClosure Ω (Fin r → cyclotomicClosure)}
  {S : Representation cyclotomicClosure H (Fin s → cyclotomicClosure)}
  {σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure}

/-- The upper return is exactly the `HasCoefficientReturn` interface, with
the original quotient character inflated along the actual quotient map. -/
theorem upper_hasCoefficientReturn (Q : CyclotomicCommonReturn N H R S σ) :
    ProjectiveIntertwiners.HasCoefficientReturn σ.toRingEquiv
      (fun ω : Ω => Q.returnCharacter (QuotientGroup.mk' N ω))
      (representationMatrixUnits R) Q.upperConjugator :=
  Q.upper_return

/-- The lower return uses the same quotient character and its original lower
conjugating matrix. -/
theorem lower_hasCoefficientReturn (Q : CyclotomicCommonReturn N H R S σ) :
    ProjectiveIntertwiners.HasCoefficientReturn σ.toRingEquiv
      (fun h : H => Q.returnCharacter (QuotientGroup.mk' N (h : Ω)))
      (representationMatrixUnits S) Q.lowerConjugator :=
  Q.lower_return

end CyclotomicCommonReturn

namespace CyclotomicMatchedPairData

variable {Ω : Type*} [Group Ω] [Finite Ω]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)}

def upperMatrixUnits (P : CyclotomicMatchedPairData N H theta A) :
    Ω →* (Matrix (Fin P.upperDimension) (Fin P.upperDimension) cyclotomicClosure)ˣ :=
  representationMatrixUnits P.upper

def lowerMatrixUnits (P : CyclotomicMatchedPairData N H theta A) :
    H →* (Matrix (Fin P.lowerDimension) (Fin P.lowerDimension) cyclotomicClosure)ˣ :=
  representationMatrixUnits P.lower

theorem upper_matrix_scalar (P : CyclotomicMatchedPairData N H theta A)
    (d : Subgroup.centralizer (N : Set Ω)) :
    (P.upperMatrixUnits (d : Ω) :
        Matrix (Fin P.upperDimension) (Fin P.upperDimension) cyclotomicClosure) =
      (P.scalarCharacter d : cyclotomicClosure) • 1 :=
  representationMatrixUnits_scalar P.upper (d : Ω) _ (P.upper_scalar d)

theorem lower_matrix_scalar (P : CyclotomicMatchedPairData N H theta A)
    (d : Subgroup.centralizer (N : Set Ω)) :
    (P.lowerMatrixUnits ⟨(d : Ω), P.geometry.centralizer_le d.property⟩ :
        Matrix (Fin P.lowerDimension) (Fin P.lowerDimension) cyclotomicClosure) =
      (P.scalarCharacter d : cyclotomicClosure) • 1 :=
  representationMatrixUnits_scalar P.lower _ _ (P.lower_scalar d)

/-- Clause (iv) supplies both matrix-return interfaces with the same original
quotient character. No return cochain is selected independently for the lower
representation. -/
theorem matrix_coefficient_returns (P : CyclotomicMatchedPairData N H theta A)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure P.alpha.field σ) :
    ProjectiveIntertwiners.HasCoefficientReturn σ.toRingEquiv
      (fun ω : Ω => (P.coefficientReturn σ hσ).returnCharacter (QuotientGroup.mk' N ω))
      P.upperMatrixUnits (P.coefficientReturn σ hσ).upperConjugator ∧
    ProjectiveIntertwiners.HasCoefficientReturn σ.toRingEquiv
      (fun h : H => (P.coefficientReturn σ hσ).returnCharacter
        (QuotientGroup.mk' N (h : Ω)))
      P.lowerMatrixUnits (P.coefficientReturn σ hσ).lowerConjugator :=
  ⟨(P.coefficientReturn σ hσ).upper_hasCoefficientReturn,
    (P.coefficientReturn σ hσ).lower_hasCoefficientReturn⟩

section Associated

variable {V : Type*} [Group V] {N₀ U : Subgroup V} [N₀.Normal]

/-- Supply the ordinary upper matrix representation to the common-lift
construction when its action kernel is the matched pair's actual centralizer. -/
def associatedUpperScalarRepresentation (P : CyclotomicMatchedPairData N H theta A)
    (D : CommonLift.Data N₀ U H)
    (hkernel : D.actionOmega.ker = Subgroup.centralizer (N : Set Ω)) :
    AssociatedProjective.ScalarRepresentation
      (K := cyclotomicClosure) (ι := Fin P.upperDimension) D where
  representation := P.upperMatrixUnits
  scalarCharacter := P.scalarCharacter.comp (MulEquiv.subgroupCongr hkernel).toMonoidHom
  scalar d := P.upper_matrix_scalar ⟨(d : Ω), hkernel.le d.property⟩

/-- The lower ordinary representation uses precisely the scalar character
already supplied by the upper bridge. -/
def associatedLowerScalarRepresentation (P : CyclotomicMatchedPairData N H theta A)
    (D : CommonLift.Data N₀ U H)
    (hkernel : D.actionOmega.ker = Subgroup.centralizer (N : Set Ω)) :
    AssociatedProjective.LowerScalarRepresentation (κ := Fin P.lowerDimension)
      D (P.associatedUpperScalarRepresentation D hkernel) where
  representation := P.lowerMatrixUnits
  scalar h hd := P.lower_matrix_scalar ⟨(h : Ω), hkernel.le hd⟩

end Associated
end CyclotomicMatchedPairData
end Feit
