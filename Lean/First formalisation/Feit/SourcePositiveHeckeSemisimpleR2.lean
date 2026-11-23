import Feit.HeckeCoxeterBasisInputR2
import Feit.PositiveCoxeterRegularR2

/-! Semisimplicity of the literal rational type A and B quotients at positive
parameters. The only explicit literature input is the standard finite
Coxeter/reduced-word basis statement. Scalar compatibility, positive weights,
self-adjoint regular matrices, faithful image, radical vanishing and descent
are derived by the checked preceding modules. Rational splitting and finite
tensor closure are distinct remaining source conclusions.
-/

noncomputable section
namespace Feit.SourcePositiveHeckeSemisimpleR2
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2 HeckeSourceParametersR2

theorem typeA_isSemisimple (hBasis : TypeABasisInput.{0})
    (n : ℕ) (hn : 1 ≤ n) (q : ℚ) (hq : 0 < q) :
    IsSemisimpleRing (TypeA ℚ n q) := by
  classical
  have hu : IsUnit q := isUnit_iff_ne_zero.mpr (ne_of_gt hq)
  let B := typeABasis hBasis ℚ n hn q hu
  let : Finite (CoxeterMatrix.A (n - 1)).Group := typeA_finite hBasis ℚ n hn q hu
  let : Fintype (CoxeterMatrix.A (n - 1)).Group := Fintype.ofFinite _
  exact PositiveCoxeterRegularR2.isSemisimple (CoxeterMatrix.A (n - 1)).toCoxeterSystem
    (fun _ => q) B.basis B.reduced_word (scalar_braid_constant _ q) (fun _ => hq)

theorem typeB_isSemisimple (hBasis : TypeBBasisInput.{0})
    (n : ℕ) (hn : 1 ≤ n) (q Q : ℚ) (hq : 0 < q) (hQ : 0 < Q) :
    IsSemisimpleRing (TypeB ℚ n q Q) := by
  classical
  have hu : IsUnit q := isUnit_iff_ne_zero.mpr (ne_of_gt hq)
  have hU : IsUnit Q := isUnit_iff_ne_zero.mpr (ne_of_gt hQ)
  let B := typeBBasis hBasis ℚ n hn q Q hu hU
  let : Finite (sourceBMatrix n).Group := typeB_finite hBasis ℚ n hn q Q hu hU
  let : Fintype (sourceBMatrix n).Group := Fintype.ofFinite _
  apply PositiveCoxeterRegularR2.isSemisimple (sourceBMatrix n).toCoxeterSystem
    (typeBParameters ℚ n q Q) B.basis B.reduced_word (typeB_scalar_braid n q Q)
  intro i
  dsimp [typeBParameters]
  split_ifs <;> assumption

end Feit.SourcePositiveHeckeSemisimpleR2
