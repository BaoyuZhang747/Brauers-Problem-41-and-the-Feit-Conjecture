import Feit.SourceUnitaryLowerSpecialHopfBaseChangeR7
import Feit.SourceUnitaryLowerSpecialSchemeR7
import Feit.ScalarExtensionHopfPullbackR7
import Feit.SpecialLinearCentralizerSchemeR6

/-! Actual categorical group base change of the ORIGINAL lower unitary
F-group. Its target is the original algebraic equality-weight block group.
The coordinate isomorphism was derived from all-algebra SAME-h splitting,
and its existing group laws were checked through genuine Hopf squares. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerSpecialGroupPullbackR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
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
local notation "J" => Index L (inverseFrobenius F L) d n lam
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "B₀" => rationalAlgebra F L d n lam hn hLang K e z hgraph
local notation "R" => SourceUnitaryLowerSpecialPointsR7.RationalRing F L d n lam hn hLang K hquad e z hgraph
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J W
local instance sourceCommRing : CommRing R :=
  SourceUnitaryLowerSpecialPointsR7.rationalCommRing F L d n lam hn hLang K hquad e z hgraph
local instance baseCommRing : CommRing
    (SourceUnitaryLowerSpecialPointsR7.BaseRing F L d n lam hn hLang K hquad e z hgraph) :=
  SourceUnitaryLowerSpecialPointsR7.baseCommRing F L d n lam hn hLang K hquad e z hgraph
local instance baseNonAssocSemiring : NonAssocSemiring
    (SourceUnitaryLowerSpecialPointsR7.BaseRing F L d n lam hn hLang K hquad e z hgraph) :=
  (SourceUnitaryLowerSpecialPointsR7.baseCommRing F L d n lam hn hLang K hquad e z hgraph).toNonAssocSemiring

def pullbackGroup : Grp (Over (Spec (CommRingCat.of L))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp.obj
    (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad B₀)

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

def groupIso : pullbackGroup F L d n lam hn hLang K hquad e z hgraph ≅
    SpecialLinearCentralizerSchemeR6.specialGroup L J W :=
  ScalarExtensionHopfPullbackR7.groupIso F L R ≪≫
    ScalarExtensionHopfSpecR7.groupIso F L R S
      (SourceUnitaryLowerSpecialHopfBaseChangeR7.equiv F L d n lam hn hLang K hquad e z hgraph hDescent)

theorem groupIso_underlying :
    (groupIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom.left=
      (pullbackSymmetry ..).hom ≫ (pullbackSpecIso F L R).hom ≫
        Spec.map (CommRingCat.ofHom
          (SourceUnitaryLowerSpecialBaseChangeR7.equiv F L d n lam hn hLang K hquad e z hgraph hDescent).symm.toRingHom) := by
  change ((_ ≫ _) ≫ _)=(_ ≫ (_ ≫ _))
  rw [Category.assoc]
  rfl

theorem groupIso_projection :
    (groupIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom.left ≫
      (SpecialLinearCentralizerSchemeR6.specialGroup L J W).X.hom=
        pullback.snd (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad B₀).X.hom
          (Spec.map (CommRingCat.ofHom (algebraMap F L))) :=
  (groupIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom.w

theorem groupIso_inverse :
    GrpObj.inv (X := (pullbackGroup F L d n lam hn hLang K hquad e z hgraph).X) ≫
      (groupIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom=
    (groupIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom.hom.hom ≫
      GrpObj.inv (X := (SpecialLinearCentralizerSchemeR6.specialGroup L J W).X) :=
  GrpObj.inv_hom _

end Feit.SourceUnitaryLowerSpecialGroupPullbackR7
