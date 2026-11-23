import Feit.TypeAOldPrimalTorusHomR9
import Feit.TypeAOldTorusChartsR9

/-! Every literally fixed determinant-one diagonal tuple lies in the
SAME original primal torus, including its actual lower-Levi condition.
The chosen coordinates recover the original tuple exactly. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.TypeAOldPrimalTorusChartR9
open Matrix ClassicalBlockRationalDLInterfaceR7 ProjectiveDiagonalCentralizerR6
open TypeADiagonalLatticesR8 TypeAOldPrimalTorusHomR9
open GeneralLinearWeightCentralizerR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)

theorem chart_torus_mem (u : DiagonalSL (Fin D.n) Lˣ) :
    chart F L D lower T u∈torusConjugate L D.n T.primalConjugator :=
  ⟨diagonalUnit L (Fin D.n) u.val,
    TypeAOldTorusChartsR9.diagonal_mem_centralizer F L D
      (fun i=>(i.val:ℤ)) u.val,rfl⟩

theorem chart_lower_mem (hlower : lower=true) (u : DiagonalSL (Fin D.n) Lˣ) :
    chart F L D lower T u∈centralizer (Fin D.n) D.weight L :=
  (centralizer (Fin D.n) D.weight L).mul_mem
    ((centralizer (Fin D.n) D.weight L).mul_mem (T.lower_primal hlower)
      (TypeAOldTorusChartsR9.diagonal_mem_centralizer F L D D.weight u.val))
    ((centralizer (Fin D.n) D.weight L).inv_mem (T.lower_primal hlower))

theorem chart_determinant (u : DiagonalSL (Fin D.n) Lˣ) :
    GeneralLinearGroup.det (chart F L D lower T u)=1 := by
  have hd : GeneralLinearGroup.det (diagonalUnit L (Fin D.n) u.val)=1 := by
    apply Units.ext
    change (Matrix.diagonal (fun i=>(u.val i:L))).det=1
    rw [Matrix.det_diagonal]
    have hu : (∏i,u.val i)=1 := u.property
    simpa only [Units.coe_prod,Units.val_one] using congrArg (fun z:Lˣ=>(z:L)) hu
  change GeneralLinearGroup.det
    (T.primalConjugator*diagonalUnit L (Fin D.n) u.val*T.primalConjugator⁻¹)=1
  simp only [map_mul,map_inv,hd,mul_one,mul_inv_cancel]

theorem chart_rational_mem (u : DiagonalSL (Fin D.n) Lˣ)
    (hu : diagonalFrobenius F L D.n T.permutation D.graph u.val=u.val) :
    chart F L D lower T u∈rationalGroup F L D lower := by
  have hp : chart F L D lower T u∈primal F L D.toFrobeniusDatum := by
    refine ⟨chart_determinant F L D lower T u,?_⟩
    change matrixFrobenius F L D.n D.permutation D.graph
      (T.primalConjugator*diagonalUnit L (Fin D.n) u.val*T.primalConjugator⁻¹)=_
    rw [T.primal_equation,hu]
    rfl
  cases lower
  · exact hp
  · exact ⟨hp,chart_lower_mem F L D true T rfl u⟩

def point (u : DiagonalSL (Fin D.n) Lˣ)
    (hu : diagonalFrobenius F L D.n T.permutation D.graph u.val=u.val) :
    torusPoints F L D lower T :=
  ⟨⟨chart F L D lower T u,chart_rational_mem F L D lower T u hu⟩,
    chart_torus_mem F L D lower T u⟩

theorem coordinates_point (u : DiagonalSL (Fin D.n) Lˣ)
    (hu : diagonalFrobenius F L D.n T.permutation D.graph u.val=u.val) :
    coordinatesHom F L D lower T (point F L D lower T u hu)=u := by
  apply chart_injective F L D lower T
  exact chart_coordinates F L D lower T (point F L D lower T u hu)

end Feit.TypeAOldPrimalTorusChartR9
