import Feit.SourceUnitaryLowerTensorComparisonR7

/-! The determinant-one part of the actual lower-algebra comparison is
natural under every scalar-algebra map, with the original ambient inclusion.
No extra point or algebra comparison is assumed. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerTensorNaturalityR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 SourceUnitaryLowerTensorComparisonR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]
  (B : Type) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]
  (f : A→ₐ[L]B)

def specialMap : specialLowerPoints F L d n lam hn hLang K hquad e z hgraph A →*
    specialLowerPoints F L d n lam hn hLang K hquad e z hgraph B where
  toFun g := ⟨QuadraticSplitUnitaryCoordinatesR7.specialMap (Fin n) F K hquad L A B f g.val,
    QuadraticUnitarySubalgebraPointsR7.map_mem (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph) A B
        (f.restrictScalars F) g.val.val g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g k := Subtype.ext (map_mul _ g.val k.val)

theorem specialMap_val (g : specialLowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    (specialMap F L d n lam hn hLang K hquad e z hgraph A B f g).val=
      QuadraticSplitUnitaryCoordinatesR7.specialMap (Fin n) F K hquad L A B f g.val := rfl

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

theorem specialComparison_natural (g : specialLowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    specialComparison F L d n lam hn hLang K hquad e z hgraph B hDescent
      (specialMap F L d n lam hn hLang K hquad e z hgraph A B f g)=
      SourceUnitaryTensorNaturalityR7.specialMap F L d n lam hn hLang K hquad e z hgraph A B f
        (specialComparison F L d n lam hn hLang K hquad e z hgraph A hDescent g) := by
  apply Subtype.ext
  rfl

end Feit.SourceUnitaryLowerTensorNaturalityR7
