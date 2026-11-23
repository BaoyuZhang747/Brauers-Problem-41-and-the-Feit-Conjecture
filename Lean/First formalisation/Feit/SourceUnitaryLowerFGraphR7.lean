import Feit.SourceUnitaryLowerTensorGraphR7
import Feit.QuadraticUnitarySubalgebraFaithfulR7

/-! The ORIGINAL corrected graph preserves the descended lower unitary
group over every commutative F-algebra. Membership is reflected along the
proved faithful field extension A -> L tensor A, so no additional descent
or flatness assumption is needed. All actions retain the same e, h and K.
The determinant-one restriction and F-algebra naturality are literal. -/

noncomputable section
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerFGraphR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelWeightedSupportR6
open SourceUnitaryLowerTensorComparisonR7 QuadraticUnitaryOriginalPointsR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (A : Type) [CommRing A] [Algebra F A]

abbrev points := QuadraticUnitarySubalgebraPointsR7.points (Fin n) F K hquad
  (rationalAlgebra F L d n lam hn hLang K e z hgraph) A

def specialPoints : Subgroup (QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :=
  (points F L d n lam hn hLang K hquad e z hgraph A).comap
    (QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A).subtype

def ambientGraph : MulAut (QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :=
  MulAut.conj (baseChangeGU F K hquad n A
    (SourceUnitaryPreferredActionsR7.graphInner F L d n lam hn hLang K hquad e z hgraph))*
      QuadraticUnitaryGraphCoordinatesR7.action (Fin n) F K hquad A

local instance specialNormal : (QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A).Normal := by
  unfold QuadraticSplitUnitaryCoordinatesR7.special RingInvolutionUnitaryTransportR7.special
  infer_instance

def ambientSpecialGraph : MulAut (QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :=
  (MulAut.conjNormal (baseChangeGU F K hquad n A
    (SourceUnitaryPreferredActionsR7.graphInner F L d n lam hn hLang K hquad e z hgraph)))*
      QuadraticUnitaryGraphCoordinatesR7.specialAction (Fin n) F K hquad A

theorem ambientSpecialGraph_val (g : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :
    (ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A g).val=
      ambientGraph F L d n lam hn hLang K hquad e z hgraph A g.val := rfl

variable (B : Type) [CommRing B] [Algebra F B] (f : A→ₐ[F]B)

theorem ambientGraph_natural (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad F A B f
      (ambientGraph F L d n lam hn hLang K hquad e z hgraph A g)=
    ambientGraph F L d n lam hn hLang K hquad e z hgraph B
      (QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad F A B f g) := by
  change QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad F A B f
    (baseChangeGU F K hquad n A _*QuadraticUnitaryGraphCoordinatesR7.action (Fin n) F K hquad A g*
      (baseChangeGU F K hquad n A _)⁻¹)=_
  rw [map_mul,map_mul,map_inv,QuadraticUnitaryGraphCoordinatesR7.action_natural,
    baseChangeGU_natural]
  rfl

theorem ambientSpecialGraph_natural (g : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :
    QuadraticSplitUnitaryCoordinatesR7.specialMap (Fin n) F K hquad F A B f
      (ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A g)=
    ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph B
      (QuadraticSplitUnitaryCoordinatesR7.specialMap (Fin n) F K hquad F A B f g) := by
  apply Subtype.ext
  exact ambientGraph_natural F L d n lam hn hLang K hquad e z hgraph A B f g.val

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

include hDescent in
theorem graph_mem (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    ambientGraph F L d n lam hn hLang K hquad e z hgraph A g∈
      points F L d n lam hn hLang K hquad e z hgraph A ↔
    g∈points F L d n lam hn hLang K hquad e z hgraph A := by
  let iota : A→ₐ[F]L⊗[F]A := Algebra.TensorProduct.includeRight
  have href (x : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :=
    QuadraticUnitarySubalgebraFaithfulR7.extension_mem_iff (F:=F) (K:=K) (A:=A) (I:=Fin n)
      (hquad:=hquad) (E:=rationalAlgebra F L d n lam hn hLang K e z hgraph) L x
  apply (href _).symm.trans
  rw [ambientGraph_natural F L d n lam hn hLang K hquad e z hgraph A (L⊗[F]A) iota]
  exact (SourceUnitaryLowerTensorGraphR7.graph_mem F L d n lam hn hLang K hquad e z hgraph
    (L⊗[F]A) hDescent (QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad F A (L⊗[F]A) iota g)).trans (href g)

include hDescent in
theorem special_graph_mem (g : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :
    ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A g∈
      specialPoints F L d n lam hn hLang K hquad e z hgraph A ↔
    g∈specialPoints F L d n lam hn hLang K hquad e z hgraph A :=
  graph_mem F L d n lam hn hLang K hquad e z hgraph A hDescent g.val

def graph : MulAut (points F L d n lam hn hLang K hquad e z hgraph A) where
  toFun g := ⟨ambientGraph F L d n lam hn hLang K hquad e z hgraph A g.val,
    (graph_mem F L d n lam hn hLang K hquad e z hgraph A hDescent g.val).mpr g.property⟩
  invFun g := ⟨(ambientGraph F L d n lam hn hLang K hquad e z hgraph A).symm g.val,
    (graph_mem F L d n lam hn hLang K hquad e z hgraph A hDescent _).mp (by
      rw [MulEquiv.apply_symm_apply];exact g.property)⟩
  left_inv g := Subtype.ext ((ambientGraph F L d n lam hn hLang K hquad e z hgraph A).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((ambientGraph F L d n lam hn hLang K hquad e z hgraph A).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext (map_mul _ g.val k.val)

def specialGraph : MulAut (specialPoints F L d n lam hn hLang K hquad e z hgraph A) where
  toFun g := ⟨ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A g.val,
    (special_graph_mem F L d n lam hn hLang K hquad e z hgraph A hDescent g.val).mpr g.property⟩
  invFun g := ⟨(ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A).symm g.val,
    (special_graph_mem F L d n lam hn hLang K hquad e z hgraph A hDescent _).mp (by
      rw [MulEquiv.apply_symm_apply];exact g.property)⟩
  left_inv g := Subtype.ext ((ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext (map_mul _ g.val k.val)

def specialMap : specialPoints F L d n lam hn hLang K hquad e z hgraph A →*
    specialPoints F L d n lam hn hLang K hquad e z hgraph B where
  toFun g := ⟨QuadraticSplitUnitaryCoordinatesR7.specialMap (Fin n) F K hquad F A B f g.val,
    QuadraticUnitarySubalgebraPointsR7.map_mem (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph) A B f g.val.val g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g k := Subtype.ext (map_mul _ g.val k.val)

theorem graph_val (g : points F L d n lam hn hLang K hquad e z hgraph A) :
    (graph F L d n lam hn hLang K hquad e z hgraph A hDescent g).val=
      ambientGraph F L d n lam hn hLang K hquad e z hgraph A g.val := rfl

theorem specialGraph_val (g : specialPoints F L d n lam hn hLang K hquad e z hgraph A) :
    (specialGraph F L d n lam hn hLang K hquad e z hgraph A hDescent g).val=
      ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A g.val := rfl

theorem inclusion_square (g : specialPoints F L d n lam hn hLang K hquad e z hgraph A) :
    (graph F L d n lam hn hLang K hquad e z hgraph A hDescent ⟨g.val.val,g.property⟩).val=
      (specialGraph F L d n lam hn hLang K hquad e z hgraph A hDescent g).val.val := rfl

theorem graph_natural (g : points F L d n lam hn hLang K hquad e z hgraph A) :
    QuadraticUnitarySubalgebraPointsR7.map (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph) A B f
        (graph F L d n lam hn hLang K hquad e z hgraph A hDescent g)=
    graph F L d n lam hn hLang K hquad e z hgraph B hDescent
      (QuadraticUnitarySubalgebraPointsR7.map (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph) A B f g) := by
  apply Subtype.ext
  exact ambientGraph_natural F L d n lam hn hLang K hquad e z hgraph A B f g.val

theorem specialGraph_natural (g : specialPoints F L d n lam hn hLang K hquad e z hgraph A) :
    specialMap F L d n lam hn hLang K hquad e z hgraph A B f
      (specialGraph F L d n lam hn hLang K hquad e z hgraph A hDescent g)=
    specialGraph F L d n lam hn hLang K hquad e z hgraph B hDescent
      (specialMap F L d n lam hn hLang K hquad e z hgraph A B f g) := by
  apply Subtype.ext
  exact ambientSpecialGraph_natural F L d n lam hn hLang K hquad e z hgraph A B f g.val

end Feit.SourceUnitaryLowerFGraphR7
