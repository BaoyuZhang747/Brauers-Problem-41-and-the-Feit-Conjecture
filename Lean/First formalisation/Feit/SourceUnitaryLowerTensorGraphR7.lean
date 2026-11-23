import Feit.SourceUnitaryLowerTensorNaturalityR7

/-! The ORIGINAL corrected graph acts on the descended lower unitary
points, and on their determinant-one subgroup, over every L-algebra.
This is restriction of the literal same-e/h ambient action. Its inclusion
and naturality squares are derived from the proved subgroup comparison. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerTensorGraphR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 SourceUnitaryLowerTensorComparisonR7
open SourceUnitaryTensorGraphR7 SourceUnitaryTensorSubgroupsR7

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
  (hDescent :
    letI : Algebra K L := e.toRingHom.toAlgebra
    letI : IsScalarTower F K L := IsScalarTower.of_algHom e
    letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
    letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
    AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

include hDescent in
theorem graph_mem (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    graphAction F L d n lam hn hLang K hquad e z hgraph A g∈
      lowerPoints F L d n lam hn hLang K hquad e z hgraph A ↔
    g∈lowerPoints F L d n lam hn hLang K hquad e z hgraph A := by
  rw [points_eq F L d n lam hn hLang K hquad e z hgraph A hDescent]
  exact SourceUnitaryTensorSubgroupsR7.graph_mem F L d n lam hn hLang K hquad e z hgraph A g

include hDescent in
theorem special_graph_mem (g : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :
    specialGraphAction F L d n lam hn hLang K hquad e z hgraph A g∈
      specialLowerPoints F L d n lam hn hLang K hquad e z hgraph A ↔
    g∈specialLowerPoints F L d n lam hn hLang K hquad e z hgraph A := by
  rw [special_points_eq F L d n lam hn hLang K hquad e z hgraph A hDescent]
  exact SourceUnitaryTensorSubgroupsR7.specialGraph_mem F L d n lam hn hLang K hquad e z hgraph A g

def graph : MulAut (lowerPoints F L d n lam hn hLang K hquad e z hgraph A) where
  toFun g := ⟨graphAction F L d n lam hn hLang K hquad e z hgraph A g.val,
    (graph_mem F L d n lam hn hLang K hquad e z hgraph A hDescent g.val).mpr g.property⟩
  invFun g := ⟨(graphAction F L d n lam hn hLang K hquad e z hgraph A).symm g.val,
    (graph_mem F L d n lam hn hLang K hquad e z hgraph A hDescent _).mp (by
      rw [MulEquiv.apply_symm_apply];exact g.property)⟩
  left_inv g := Subtype.ext ((graphAction F L d n lam hn hLang K hquad e z hgraph A).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((graphAction F L d n lam hn hLang K hquad e z hgraph A).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext (map_mul _ g.val k.val)

def specialGraph : MulAut (specialLowerPoints F L d n lam hn hLang K hquad e z hgraph A) where
  toFun g := ⟨specialGraphAction F L d n lam hn hLang K hquad e z hgraph A g.val,
    (special_graph_mem F L d n lam hn hLang K hquad e z hgraph A hDescent g.val).mpr g.property⟩
  invFun g := ⟨(specialGraphAction F L d n lam hn hLang K hquad e z hgraph A).symm g.val,
    (special_graph_mem F L d n lam hn hLang K hquad e z hgraph A hDescent _).mp (by
      rw [MulEquiv.apply_symm_apply];exact g.property)⟩
  left_inv g := Subtype.ext ((specialGraphAction F L d n lam hn hLang K hquad e z hgraph A).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((specialGraphAction F L d n lam hn hLang K hquad e z hgraph A).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext (map_mul _ g.val k.val)

theorem graph_val (g : lowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    (graph F L d n lam hn hLang K hquad e z hgraph A hDescent g).val=
      graphAction F L d n lam hn hLang K hquad e z hgraph A g.val := rfl

theorem specialGraph_val (g : specialLowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    (specialGraph F L d n lam hn hLang K hquad e z hgraph A hDescent g).val=
      specialGraphAction F L d n lam hn hLang K hquad e z hgraph A g.val := rfl

theorem inclusion_square (g : specialLowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    (graph F L d n lam hn hLang K hquad e z hgraph A hDescent ⟨g.val.val,g.property⟩).val=
      (specialGraph F L d n lam hn hLang K hquad e z hgraph A hDescent g).val.val := rfl

variable (B : Type) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]
  (f : A→ₐ[L]B)

theorem graph_natural (g : lowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    QuadraticUnitarySubalgebraPointsR7.map (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph) A B (f.restrictScalars F)
        (graph F L d n lam hn hLang K hquad e z hgraph A hDescent g)=
    graph F L d n lam hn hLang K hquad e z hgraph B hDescent
      (QuadraticUnitarySubalgebraPointsR7.map (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph) A B (f.restrictScalars F) g) := by
  apply Subtype.ext
  exact graphAction_natural F L d n lam hn hLang K hquad e z hgraph A B f g.val

theorem specialGraph_natural (g : specialLowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    SourceUnitaryLowerTensorNaturalityR7.specialMap F L d n lam hn hLang K hquad e z hgraph A B f
      (specialGraph F L d n lam hn hLang K hquad e z hgraph A hDescent g)=
    specialGraph F L d n lam hn hLang K hquad e z hgraph B hDescent
      (SourceUnitaryLowerTensorNaturalityR7.specialMap F L d n lam hn hLang K hquad e z hgraph A B f g) := by
  apply Subtype.ext
  exact SourceUnitaryTensorSubgroupsR7.specialGraph_natural F L d n lam hn hLang K hquad e z hgraph A B f g.val

end Feit.SourceUnitaryLowerTensorGraphR7
