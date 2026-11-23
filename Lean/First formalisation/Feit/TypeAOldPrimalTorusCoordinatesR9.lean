import Feit.ClassicalDiagonalTorusCoordinatesR7
import Feit.TypeADiagonalLatticesR8

/-! Coordinates on every actual primal torus point in its SAME chosen
chart. The determinant-one constraint follows from the original primal
group membership. No coordinate witness is supplied as an assumption. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.TypeAOldPrimalTorusCoordinatesR9
open Matrix ClassicalBlockRationalDLInterfaceR7 ProjectiveDiagonalCentralizerR6
open TypeADiagonalLatticesR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)

theorem exists_coordinates (t : torusPoints F L D lower T) :
    ∃u : Fin D.n→Lˣ,
      t.val.val=T.primalConjugator*diagonalUnit L (Fin D.n) u*T.primalConjugator⁻¹ ∧
      (∏i,u i)=1 := by
  have ht : t.val.val∈torusConjugate L D.n T.primalConjugator := t.property
  obtain ⟨g,hg,hgt⟩ := ht
  obtain ⟨u,hu⟩ := ClassicalDiagonalTorusCoordinatesR7.exists_diagonal L D.n g hg
  have htu : t.val.val=T.primalConjugator*diagonalUnit L (Fin D.n) u*T.primalConjugator⁻¹ := by
    change T.primalConjugator*g*T.primalConjugator⁻¹=t.val.val at hgt
    rw [hu] at hgt
    exact hgt.symm
  have hp : t.val.val∈primal F L D.toFrobeniusDatum := by
    have hx := t.val.property
    cases lower
    · exact hx
    · exact hx.1
  have hd : GeneralLinearGroup.det (diagonalUnit L (Fin D.n) u)=1 := by
    have he : GeneralLinearGroup.det t.val.val=1 := hp.1
    rw [htu] at he
    simpa [map_mul,map_inv,mul_comm,mul_left_comm,mul_assoc] using he
  refine ⟨u,htu,?_⟩
  apply Units.ext
  have he := congrArg (fun v : Lˣ=>(v:L)) hd
  change (Matrix.diagonal (fun i=>(u i:L))).det=1 at he
  rw [Matrix.det_diagonal] at he
  simpa only [Units.coe_prod,Units.val_one] using he

def coordinates (t : torusPoints F L D lower T) : DiagonalSL (Fin D.n) Lˣ :=
  ⟨(exists_coordinates F L D lower T t).choose,
    (exists_coordinates F L D lower T t).choose_spec.2⟩

theorem coordinates_value (t : torusPoints F L D lower T) :
    t.val.val=T.primalConjugator*
      diagonalUnit L (Fin D.n) (coordinates F L D lower T t).val*T.primalConjugator⁻¹ :=
  (exists_coordinates F L D lower T t).choose_spec.1

theorem coordinates_product (t : torusPoints F L D lower T) :
    (∏i,(coordinates F L D lower T t).val i)=1 :=
  (exists_coordinates F L D lower T t).choose_spec.2

end Feit.TypeAOldPrimalTorusCoordinatesR9
