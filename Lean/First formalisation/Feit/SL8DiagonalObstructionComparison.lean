import Feit.SL8DiagonalQuotientNaturality
import Feit.E7FiniteFieldDescentObstruction

/-! The torus lifting obstruction agrees with the whole SL8 sign-quotient
obstruction through the proved actual diagonal embedding. The comparison
is an equality of literal square-one units, both over fixed closure points
and after exact finite-field descent. No E7 embedding is inferred. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice

variable {K : Type*} [Field K]

theorem characterDiagonal_fieldDifference (f : K →+* K) (z : ACharacterTorus K) :
    (characterDiagonalEquiv K (Multiplicative.ofAdd (fieldPointMap f z - z))).1 =
      Matrix.SpecialLinearGroup.map f (characterDiagonalEquiv K (Multiplicative.ofAdd z)).1 *
        (characterDiagonalEquiv K (Multiplicative.ofAdd z)).1⁻¹ := by
  have h : characterDiagonalEquiv K (Multiplicative.ofAdd (fieldPointMap f z - z)) =
      diagonalFieldMap f (characterDiagonalEquiv K (Multiplicative.ofAdd z)) *
        (characterDiagonalEquiv K (Multiplicative.ofAdd z))⁻¹ := by
    rw [characterDiagonalEquiv_natural, ← map_inv, ← map_mul]
    rfl
  exact congrArg Subtype.val h

variable (k : Type*) [Field k] [Fintype k]

theorem fixedCharacterTorusToSL8Quotient_representative
    (t : characterFixedPoints (finiteFieldClosureFrobenius k) ECharacter)
    (z : ACharacterTorus (AlgebraicClosure k)) (hz : characterPointMap z = t.1) :
    QuotientGroup.mk' (sl8Signs (AlgebraicClosure k))
      (characterDiagonalEquiv (AlgebraicClosure k) (Multiplicative.ofAdd z)).1 =
        (fixedCharacterTorusToSL8Quotient k (Multiplicative.ofAdd t)).1 := by
  have hd : diagonalCharacterMap (AlgebraicClosure k)
      (characterDiagonalEquiv (AlgebraicClosure k) (Multiplicative.ofAdd z)) =
        Multiplicative.ofAdd t.1 := by
    change Multiplicative.ofAdd (characterPointMap
      ((characterDiagonalEquiv (AlgebraicClosure k)).symm
        (characterDiagonalEquiv (AlgebraicClosure k) (Multiplicative.ofAdd z))).toAdd) = _
    rw [MulEquiv.symm_apply_apply]
    exact congrArg Multiplicative.ofAdd hz
  change diagonalQuotientMap (AlgebraicClosure k)
    (characterDiagonalEquiv (AlgebraicClosure k) (Multiplicative.ofAdd z)) =
      characterTorusToSL8Quotient (AlgebraicClosure k) (Multiplicative.ofAdd t.1)
  rw [← characterTorusToSL8Quotient_diagonal, hd]

theorem sl8_torus_obstruction_agreement
    (t : characterFixedPoints (finiteFieldClosureFrobenius k) ECharacter) :
    sl8MuTwoObstruction k (fixedCharacterTorusToSL8Quotient k (Multiplicative.ofAdd t)) =
      (closureKernelMuTwoDescentEquiv k
        (fixedPointObstruction (finiteFieldClosureFrobenius k) t)).toMul := by
  let z := chosenCharacterLift t.1
  have hz : characterPointMap z = t.1 := chosenCharacterLift_spec t.1
  change (muTwoFieldEquiv (algebraMap k (AlgebraicClosure k))).symm
    (sl8SignsMuTwoEquiv (AlgebraicClosure k)
      (sl8SignObstruction k (fixedCharacterTorusToSL8Quotient k (Multiplicative.ofAdd t)))) =
    (muTwoFieldEquiv (algebraMap k (AlgebraicClosure k))).symm
      ((kernelMuTwoEquiv (AlgebraicClosure k)
        (fixedPointObstruction (finiteFieldClosureFrobenius k) t)).toMul)
  apply congrArg (muTwoFieldEquiv (algebraMap k (AlgebraicClosure k))).symm
  apply Subtype.ext
  apply Units.ext
  change (sl8SignObstruction k
    (fixedCharacterTorusToSL8Quotient k (Multiplicative.ofAdd t))).1 0 0 =
      (((fixedPointObstruction (finiteFieldClosureFrobenius k) t).1
        (coordinateCharacter 0)).toMul : AlgebraicClosure k)
  rw [sl8SignObstruction_representative k _
    (characterDiagonalEquiv (AlgebraicClosure k) (Multiplicative.ofAdd z)).1
    (fixedCharacterTorusToSL8Quotient_representative k t z hz),
    fixedPointObstruction_eq_difference _ t z hz]
  change (Matrix.SpecialLinearGroup.map (finiteFieldClosureFrobenius k)
      (characterDiagonalEquiv (AlgebraicClosure k) (Multiplicative.ofAdd z)).1 *
      (characterDiagonalEquiv (AlgebraicClosure k) (Multiplicative.ofAdd z)).1⁻¹) 0 0 = _
  rw [← characterDiagonal_fieldDifference]
  rfl

def finiteCharacterTorusToSL8Quotient : Multiplicative (ECharacterTorus k) →*
    sl8QuotientFixed k :=
  (fixedCharacterTorusToSL8Quotient k).comp
    (finiteFieldCharacterEquiv k).toMultiplicative.toMonoidHom

theorem finiteCharacterTorusToSL8Quotient_diagonal (g : diagonalSL k) :
    finiteCharacterTorusToSL8Quotient k (diagonalCharacterMap k g) =
      finiteSL8Projection k g.1 := by
  apply Subtype.ext
  change characterTorusToSL8Quotient (AlgebraicClosure k)
    (Multiplicative.ofAdd (fieldPointMap (algebraMap k (AlgebraicClosure k))
      (diagonalCharacterMap k g).toAdd)) = _
  rw [← diagonalCharacterMap_natural, characterTorusToSL8Quotient_diagonal]
  rfl

theorem sl8_finite_torus_obstruction_agreement (t : ECharacterTorus k) :
    sl8MuTwoObstruction k (finiteCharacterTorusToSL8Quotient k (Multiplicative.ofAdd t)) =
      (finiteFieldTorusObstruction k t).toMul :=
  sl8_torus_obstruction_agreement k (finiteFieldCharacterEquiv k t)

end Feit.E7CoordinateLattice
