import Feit.SourceUnitaryLowerSpecialBaseChangeR7
import Feit.QuadraticSpecialUnitarySplitBaseChangeR7
import Feit.QuadraticUnitarySubalgebraSpecialInclusionR7
import Feit.SpecialLinearAmbientCoordinateR6
import Feit.ScalarExtensionPullbackNaturalityR7

/-! The original lower SU inclusion commutes with the actual ambient
splitting and SAME-h coordinates. The algebra square follows from literal
all-algebra points; no inclusion-comparison premise is supplied. -/
noncomputable section
open CategoryTheory Opposite
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitarySpecialInclusionCoordinatesR7
private theorem special_coordinate_ext (K I : Type) [CommRing K]
    [Fintype I] [DecidableEq I] (w : I → ℤ)
    {A : Type} [CommRing A] [Algebra K A]
    (f g : SpecialLinearCentralizerCoordinateR6.SpecialRing K I w →ₐ[K] A)
    (hfg : SpecialLinearCentralizerCoordinateR6.toSpecial K I w f=
      SpecialLinearCentralizerCoordinateR6.toSpecial K I w g) : f=g :=
  (SpecialLinearCentralizerCoordinateR6.coordinateEquiv K I w).injective hfg

section Generic
variable (I F K : Type) [Fintype I] [DecidableEq I] [Field F] [Finite F]
  [Field K] [Algebra F K] (hquad : Module.finrank F K=2)
  (E : Subalgebra K (Matrix I I K))
local instance lowerCommRing (D : Subalgebra K (Matrix I I K)) : CommRing
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing I F K hquad D) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.AmbientRing I F K hquad ⧸
    QuadraticUnitarySubalgebraCoordinateR7.equationIdeal I F K hquad D))
local instance specialCommRing (D : Subalgebra K (Matrix I I K)) : CommRing
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing I F K hquad D) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing I F K hquad D ⧸
    QuadraticUnitarySubalgebraSpecialCoordinateR7.determinantIdeal I F K hquad D))
def rationalPullback :
    QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing I F K hquad ⊤ →ₐ[F]
      QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing I F K hquad E :=
  (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusionCoordinateGroup I F K hquad E).hom.hom.unop.hom

theorem rationalPullback_points (A : Type) [CommRing A] [Algebra F A]
    (f : QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing I F K hquad E →ₐ[F] A) :
    QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad ⊤
      (f.comp (rationalPullback I F K hquad E))=
    QuadraticUnitarySubalgebraSpecialInclusionR7.pointInclusion I F K hquad E A
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad E f) :=
  QuadraticUnitarySubalgebraSpecialInclusionR7.inclusionCoordinate_point I F K hquad E
    (CommAlgCat.of F A) (CommAlgCat.ofHom f).op
end Generic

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
local notation "R₀" => SourceUnitaryLowerSpecialPointsR7.RationalRing F L d n lam hn hLang K hquad e z hgraph
local notation "R" => SourceUnitaryLowerSpecialPointsR7.BaseRing F L d n lam hn hLang K hquad e z hgraph
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J W

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

local notation "v" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
local notation "h" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "Rtop" => QuadraticSpecialUnitarySplitPointsR7.RationalRing (Fin n) F K hquad
local notation "j" => rationalPullback (Fin n) F K hquad B₀
local notation "EL" => SourceUnitaryLowerSpecialBaseChangeR7.equiv F L d n lam hn hLang K hquad e z hgraph hDescent
local notation "EA" => QuadraticSpecialUnitarySplitBaseChangeR7.equiv (Fin n) J F K hquad L e v h
local notation "jL" => SpecialLinearAmbientCoordinateR6.ambientPullback L J W

variable (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

theorem point_inclusion (g : QuadraticUnitarySubalgebraSpecialR7.points (Fin n) F K hquad B₀ A) :
    QuadraticSpecialUnitarySplitPointsR7.pointEquiv (Fin n) J F K hquad L e v h A
      (QuadraticUnitarySubalgebraSpecialInclusionR7.pointInclusion (Fin n) F K hquad B₀ A g)=
    SpecialLinearWeightProperR6.forgetWeights J W A
      (SourceUnitaryLowerSpecialPointsR7.pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent g) := by
  apply Subtype.ext
  apply SpecialLinearGroup.toGL_injective
  rw [QuadraticSpecialUnitarySplitPointsR7.pointEquiv_toGL]
  have hi := congrArg Subtype.val
    (SourceUnitaryLowerSpecialPointsR7.pointEquiv_inclusion F L d n lam hn hLang K hquad e z hgraph A hDescent g)
  exact hi.symm

theorem restrict_tensor (f : R →ₐ[L] A) :
    QuadraticSpecialUnitarySplitPointsR7.restrict (Fin n) F K hquad L A
      (f.comp (ScalarExtensionPullbackNaturalityR7.tensorMap F L Rtop R₀ j))=
    (SourceUnitaryLowerSpecialPointsR7.restrict F L d n lam hn hLang K hquad e z hgraph A f).comp j := by
  ext x
  change f (ScalarExtensionPullbackNaturalityR7.tensorMap F L Rtop R₀ j (1 ⊗ₜ[F] x))=f (1 ⊗ₜ[F] j x)
  rw [ScalarExtensionPullbackNaturalityR7.tensorMap_right]

theorem homEquiv_inclusion (f : R →ₐ[L] A) :
    SpecialLinearCentralizerCoordinateR6.toSpecial L J (fun _=>0)
      (QuadraticSpecialUnitarySplitPointsR7.homEquiv (Fin n) J F K hquad L e v h A
        (f.comp (ScalarExtensionPullbackNaturalityR7.tensorMap F L Rtop R₀ j)))=
    SpecialLinearWeightProperR6.forgetWeights J W A
      (SourceUnitaryLowerSpecialPointsR7.pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent
        (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad B₀
          (SourceUnitaryLowerSpecialPointsR7.restrict F L d n lam hn hLang K hquad e z hgraph A f))) := by
  rw [QuadraticSpecialUnitarySplitPointsR7.homEquiv_points,
    restrict_tensor F L d n lam hn hLang K hquad e z hgraph A f,
    rationalPullback_points,
    point_inclusion F L d n lam hn hLang K hquad e z hgraph hDescent A]

theorem homEquiv_square (f : S →ₐ[L] A) :
    QuadraticSpecialUnitarySplitPointsR7.homEquiv (Fin n) J F K hquad L e v h A
      ((f.comp (EL).toAlgHom).comp (ScalarExtensionPullbackNaturalityR7.tensorMap F L Rtop R₀ j))=
      f.comp jL := by
  apply special_coordinate_ext L J (fun _=>0) (A := A)
  exact (homEquiv_inclusion F L d n lam hn hLang K hquad e z hgraph hDescent A
    (f.comp (EL).toAlgHom)).trans
      ((congrArg (SpecialLinearWeightProperR6.forgetWeights J W A)
        (SourceUnitaryLowerSpecialBaseChangeR7.points_diagram
          F L d n lam hn hLang K hquad e z hgraph hDescent A f)).trans
        (SpecialLinearAmbientCoordinateR6.toSpecial_ambientPullback L J W f).symm)

theorem coordinate_square :
    (EL).toAlgHom.comp (ScalarExtensionPullbackNaturalityR7.tensorMap F L Rtop R₀ j)=
      (jL).comp (EA).toAlgHom := by
  apply (QuadraticSpecialUnitarySplitPointsR7.homEquiv (Fin n) J F K hquad L e v h S).injective
  rw [QuadraticSpecialUnitarySplitBaseChangeR7.homEquiv_precompose]
  simpa only [AlgHom.id_comp] using
    homEquiv_square F L d n lam hn hLang K hquad e z hgraph hDescent S (AlgHom.id L S)

end Feit.SourceUnitarySpecialInclusionCoordinatesR7
