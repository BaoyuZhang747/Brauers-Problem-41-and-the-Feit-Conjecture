import Feit.PairedCyclicProductToralDomainR9

/-! The literal polynomial squares determine both point automorphisms of a
native word datum. Equality of its actual matrix data therefore identifies
the full datum, preserving the same chosen source witness. -/
noncomputable section
namespace Feit.TypeAPairedWordExtR10
open Matrix PairedCyclicProductToralDomainR9
variable (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] {r n : ℕ}

theorem primal_eq_of_matrix {D E : WordDatum L p r n}
    (h : D.toMatrixData=E.toMatrixData) : D.primal=E.primal := by
  apply MulEquiv.ext
  intro g
  calc
    D.primal g=primalPolynomial L p D.toMatrixData L g := D.primal_square g
    _=primalPolynomial L p E.toMatrixData L g :=
      congrArg (fun M => primalPolynomial L p M L g) h
    _=E.primal g := (E.primal_square g).symm

theorem dual_eq_of_matrix {D E : WordDatum L p r n}
    (h : D.toMatrixData=E.toMatrixData) : D.dual=E.dual := by
  apply MulEquiv.ext
  intro g
  choose x hx using fun j => ProjGenLinGroup.mk_surjective (g j)
  have hg : (fun j => ProjGenLinGroup.mk (x j))=g := funext hx
  rw [←hg,D.dual_square,E.dual_square,h]

theorem ext_matrix {D E : WordDatum L p r n}
    (h : D.toMatrixData=E.toMatrixData) : D=E := by
  have hp := primal_eq_of_matrix L p h
  have hd := dual_eq_of_matrix L p h
  cases D
  cases E
  cases h
  cases hp
  cases hd
  rfl

end Feit.TypeAPairedWordExtR10
