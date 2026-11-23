import Feit.SpecialLinearStrictSchemeR6
import Feit.SpecialLinearTriangularAmbientR6
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! Actual algebraic-group hypotheses for the existing split SL model and
its strict weighted triangular kernel. All schemes, coordinate rings and
inclusions are the previously constructed objects. Finite type is derived
from the finite polynomial determinant localization and literal quotients.
No homogeneous quotient input is imported or used, and no stability of the
ordered subgroup under a unitary Frobenius is asserted.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictAlgebraicR8
universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

local instance parabolicCommRing : CommRing (SpecialLinearStrictCoordinateR6.ParabolicRing K I w) :=
  inferInstanceAs (CommRing (SpecialLinearTriangularCoordinateR6.SpecialRing K I w))
local instance kernelCommRing : CommRing (SpecialLinearStrictCoordinateR6.KernelRing K I w) :=
  inferInstanceAs (CommRing (SpecialLinearStrictCoordinateR6.ParabolicRing K I w ⧸
    SpecialLinearStrictCoordinateR6.identityFiberIdeal K I w))

local instance glFiniteType :
    Algebra.FiniteType K (GeneralLinearCoordinateAlgebraR6.CoordinateRing K I) :=
  inferInstance
local instance centralizerFiniteType :
    Algebra.FiniteType K (GeneralLinearCentralizerCoordinateR6.CentralizerRing K I w) :=
  inferInstance
local instance specialFiniteType :
    Algebra.FiniteType K (SpecialLinearCentralizerCoordinateR6.SpecialRing K I w) :=
  inferInstance
local instance triangularFiniteType :
    Algebra.FiniteType K (GeneralLinearTriangularCoordinateR6.TriangularRing K I w) :=
  inferInstance
local instance specialTriangularFiniteType :
    Algebra.FiniteType K (SpecialLinearTriangularCoordinateR6.SpecialRing K I w) :=
  inferInstance
local instance kernelFiniteType :
    Algebra.FiniteType K (SpecialLinearStrictCoordinateR6.KernelRing K I w) := by
  letI : Algebra.FiniteType K (SpecialLinearStrictCoordinateR6.ParabolicRing K I w) :=
    specialTriangularFiniteType K I w
  exact Algebra.FiniteType.of_surjective
    (SpecialLinearStrictCoordinateR6.kernelQuotient K I w) Ideal.Quotient.mk_surjective

abbrev ambientGroup := SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _ => 0)
abbrev strictGroup := SpecialLinearStrictSchemeR6.kernelGroup K I w

/-- The existing strict subgroup followed by the existing ambient SL inclusion. -/
def inclusion : strictGroup K I w ⟶ ambientGroup K I :=
  SpecialLinearStrictSchemeR6.inclusion K I w ≫
    SpecialLinearTriangularAmbientR6.ambientInclusion K I w

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion K I w).hom.hom.left := by
  letI := SpecialLinearStrictSchemeR6.inclusion_isClosedImmersion K I w
  letI := SpecialLinearTriangularAmbientR6.ambientInclusion_isClosedImmersion K I w
  change IsClosedImmersion ((SpecialLinearStrictSchemeR6.inclusion K I w).hom.hom.left ≫
    (SpecialLinearTriangularAmbientR6.ambientInclusion K I w).hom.hom.left)
  infer_instance

theorem ambient_isAffine : IsAffine (ambientGroup K I).X.left := by
  change IsAffine (Spec (CommRingCat.of
    (SpecialLinearCentralizerCoordinateR6.SpecialRing K I (fun _ => 0))))
  infer_instance

theorem strict_isAffine : IsAffine (strictGroup K I w).X.left := by
  change IsAffine (Spec (CommRingCat.of (SpecialLinearStrictCoordinateR6.KernelRing K I w)))
  infer_instance

theorem ambient_locallyOfFiniteType : LocallyOfFiniteType (ambientGroup K I).X.hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
    (algebraMap K (SpecialLinearCentralizerCoordinateR6.SpecialRing K I (fun _ => 0)))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem strict_locallyOfFiniteType : LocallyOfFiniteType (strictGroup K I w).X.hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
    (algebraMap K (SpecialLinearStrictCoordinateR6.KernelRing K I w))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem ambient_quasiCompact : QuasiCompact (ambientGroup K I).X.hom := by
  change QuasiCompact (Spec.map (CommRingCat.ofHom
    (algebraMap K (SpecialLinearCentralizerCoordinateR6.SpecialRing K I (fun _ => 0)))))
  infer_instance

theorem strict_quasiCompact : QuasiCompact (strictGroup K I w).X.hom := by
  change QuasiCompact (Spec.map (CommRingCat.ofHom
    (algebraMap K (SpecialLinearStrictCoordinateR6.KernelRing K I w))))
  infer_instance

end Feit.SpecialLinearStrictAlgebraicR8
