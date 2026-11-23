import Feit.CoinducedTransportBaseChangeR13

/-! Entrywise extension of the actual coefficient operator preserves composition,
identity and scalar multiplication. These laws transport the same lower factor. -/
noncomputable section
namespace Feit.CoordinateOperatorScalarLawsR13
open CoinducedTransportBaseChangeR13

variable {K F I : Type*} [Field K] [Field F] [Algebra K F]
  [Fintype I] [DecidableEq I]

theorem operator_comp (p q : Module.End K (I → K)) :
    operator (F := F) (p.comp q) = (operator p).comp (operator q) := by
  apply LinearMap.toMatrix'.injective
  simp only [operator, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_comp,
    Matrix.map_mul]

theorem operator_smul (c : K) (q : Module.End K (I → K)) :
    operator (F := F) (c • q) = algebraMap K F c • operator q := by
  apply LinearMap.toMatrix'.injective
  simp only [operator, LinearMap.toMatrix'_toLin', map_smul]
  ext i j
  exact map_mul (algebraMap K F) c (LinearMap.toMatrix' q i j)

theorem operator_one : operator (F := F) (1 : Module.End K (I → K)) = 1 := by
  simp only [operator, LinearMap.toMatrix'_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one]
  rfl

theorem operator_factor {H : Type*} [Mul H] (q : H → Module.End K (I → K))
    (c : H → H → K)
    (hq : ∀ g h, (q g).comp (q h) = c g h • q (g * h)) (g h : H) :
    (operator (F := F) (q g)).comp (operator (q h)) =
      algebraMap K F (c g h) • operator (q (g * h)) := by
  rw [← operator_comp, hq, operator_smul]

end Feit.CoordinateOperatorScalarLawsR13
