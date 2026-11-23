import Feit.TypeANativeLocalTorusChartR10
import Feit.TypeAVaryingTorusTupleR10

/-! Actual fixed primal points satisfy the literal signed coordinate
recurrence in every supplied diagonal chart. No fixed-coordinate premise
is added: it follows from the original rational group membership. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeANativeTorusCoordinatesR10
open Matrix PairedCyclicProductToralDomainR9 ProjectiveDiagonalCentralizerR6
open TypeANativeLocalTorusChartR10
variable (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  {r n : ℕ} (D : WordDatum L p r n) (lower : Bool) (T : TorusPair L p D lower)

theorem primal_coordinates_step (t : torusPoints L p D lower T)
    (u : Index r→Fin n→Lˣ)
    (hu : ∀j,t.val.val j=T.primalConjugator j*diagonalUnit L (Fin n) (u j)*
      (T.primalConjugator j)⁻¹) (j : Index r) (i : Fin n) :
    u (next r j) (T.permutation j i)=
      u j i^(SignedPrimeTorusDenominatorR8.signedPrimePower p (D.step j) (D.graph j)) := by
  have he := primal_point L p D t.val.val j
  have hfix : D.primal t.val.val=t.val.val := t.val.property.1
  rw [hfix,hu (next r j),hu j,primal_chart L p D lower T j] at he
  have hd := mul_left_cancel (mul_right_cancel he)
  have hi := congrArg (fun g : GeneralLinearGroup (Fin n) L=>
    g.val (T.permutation j i) (T.permutation j i)) hd
  rw [←TypeAVaryingTorusTupleR10.unitPower_eq L p L]
  apply Units.ext
  simpa only [diagonalUnit,Matrix.diagonal_apply_eq,Equiv.symm_apply_apply] using hi

end Feit.TypeANativeTorusCoordinatesR10
