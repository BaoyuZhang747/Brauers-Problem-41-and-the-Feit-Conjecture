import Feit.SourceUnitaryLowerTensorComparisonR7
import Feit.QuadraticUnitarySubalgebraCoordinateR7
import Feit.GeneralLinearCentralizerCoordinateR6
import Feit.NoncommutativeScalarTowerR7

/-! The actual lower unitary coordinate algebra, after extension to the
original splitting field, has the natural algebra-map functor of the original
weight centralizer. The point map is the literal SAME-h unitary splitting and
source reindexing; the quadratic embedding and original labels are retained. -/

noncomputable section
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerCoordinatePointsR7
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

abbrev RationalRing := QuadraticUnitarySubalgebraCoordinateR7.CoordinateRing (Fin n) F K hquad B₀
instance rationalCommRing : CommRing (RationalRing F L d n lam hn hLang K hquad e z hgraph) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.CoordinateRing (Fin n) F K hquad B₀))
abbrev BaseRing := L ⊗[F] RationalRing F L d n lam hn hLang K hquad e z hgraph
instance baseCommRing : CommRing (BaseRing F L d n lam hn hLang K hquad e z hgraph) :=
  inferInstanceAs (CommRing (L ⊗[F] RationalRing F L d n lam hn hLang K hquad e z hgraph))

variable (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

def restrict (f : BaseRing F L d n lam hn hLang K hquad e z hgraph →ₐ[L] A) :
    RationalRing F L d n lam hn hLang K hquad e z hgraph →ₐ[F] A :=
  (AlgHom.liftEquiv F L (RationalRing F L d n lam hn hLang K hquad e z hgraph) A).symm f

theorem restrict_apply (f : BaseRing F L d n lam hn hLang K hquad e z hgraph →ₐ[L] A)
    (x : RationalRing F L d n lam hn hLang K hquad e z hgraph) :
    restrict F L d n lam hn hLang K hquad e z hgraph A f x=f (1 ⊗ₜ[F] x) := rfl

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

def pointEquiv : lowerPoints F L d n lam hn hLang K hquad e z hgraph A ≃*
    GeneralLinearWeightCentralizerR6.centralizer J W A where
  toFun g := ⟨SourceUnitaryTensorGraphR7.coordinates F L d n lam hn hLang K hquad e A g.val,
    (mem_lowerPoints_iff F L d n lam hn hLang K hquad e z hgraph A hDescent g.val).mp g.property⟩
  invFun g := ⟨(SourceUnitaryTensorGraphR7.coordinates F L d n lam hn hLang K hquad e A).symm g.val,by
    apply (mem_lowerPoints_iff F L d n lam hn hLang K hquad e z hgraph A hDescent _).mpr
    change SourceUnitaryTensorGraphR7.coordinates F L d n lam hn hLang K hquad e A
      ((SourceUnitaryTensorGraphR7.coordinates F L d n lam hn hLang K hquad e A).symm g.val)∈
        GeneralLinearWeightCentralizerR6.centralizer J W A
    rw [MulEquiv.apply_symm_apply]
    exact g.property⟩
  left_inv g := Subtype.ext ((SourceUnitaryTensorGraphR7.coordinates F L d n lam hn hLang K hquad e A).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((SourceUnitaryTensorGraphR7.coordinates F L d n lam hn hLang K hquad e A).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext (map_mul _ g.val k.val)

theorem pointEquiv_val (g : lowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    (pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent g).val=
      SourceUnitaryTensorGraphR7.coordinates F L d n lam hn hLang K hquad e A g.val := rfl

def homEquiv : (BaseRing F L d n lam hn hLang K hquad e z hgraph →ₐ[L] A) ≃
    (GeneralLinearCentralizerCoordinateR6.CentralizerRing L J W →ₐ[L] A) :=
  (((AlgHom.liftEquiv F L (RationalRing F L d n lam hn hLang K hquad e z hgraph) A).symm.trans
    (QuadraticUnitarySubalgebraCoordinateR7.coordinateEquiv (Fin n) F K hquad B₀)).trans
    (pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent).toEquiv).trans
    (GeneralLinearCentralizerCoordinateR6.coordinateEquiv L J W).symm

theorem homEquiv_points (f : BaseRing F L d n lam hn hLang K hquad e z hgraph →ₐ[L] A) :
    GeneralLinearCentralizerCoordinateR6.toCentralizer L J W
      (homEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent f)=
    pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent
      (QuadraticUnitarySubalgebraCoordinateR7.toPoints (Fin n) F K hquad B₀
        (restrict F L d n lam hn hLang K hquad e z hgraph A f)) := by
  change GeneralLinearCentralizerCoordinateR6.toCentralizer L J W
    (GeneralLinearCentralizerCoordinateR6.fromCentralizer L J W _)=_
  exact GeneralLinearCentralizerCoordinateR6.toCentralizer_fromCentralizer L J W _

variable (B : Type) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]

theorem restrict_comp (f : BaseRing F L d n lam hn hLang K hquad e z hgraph →ₐ[L] A)
    (g : A →ₐ[L] B) :
    restrict F L d n lam hn hLang K hquad e z hgraph B (g.comp f)=
      (g.restrictScalars F).comp (restrict F L d n lam hn hLang K hquad e z hgraph A f) := by
  apply AlgHom.ext
  intro x
  rfl

theorem pointEquiv_natural (f : A →ₐ[L] B)
    (g : lowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    pointEquiv F L d n lam hn hLang K hquad e z hgraph B hDescent
      (QuadraticUnitarySubalgebraPointsR7.map (Fin n) F K hquad B₀ A B (f.restrictScalars F) g)=
    GeneralLinearWeightCentralizerR6.map J W f.toRingHom
      (pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent g) := by
  apply Subtype.ext
  exact SourceUnitaryTensorNaturalityR7.coordinates_natural F L d n lam hn hLang K hquad e A B f g.val

theorem homEquiv_natural (f : BaseRing F L d n lam hn hLang K hquad e z hgraph →ₐ[L] A)
    (g : A →ₐ[L] B) :
    homEquiv F L d n lam hn hLang K hquad e z hgraph B hDescent (g.comp f)=
      g.comp (homEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent f) := by
  apply (GeneralLinearCentralizerCoordinateR6.coordinateEquiv L J W).injective
  change GeneralLinearCentralizerCoordinateR6.toCentralizer L J W _=
    GeneralLinearCentralizerCoordinateR6.toCentralizer L J W _
  rw [homEquiv_points,GeneralLinearCentralizerCoordinateR6.toCentralizer_comp,
    homEquiv_points,restrict_comp,QuadraticUnitarySubalgebraCoordinateR7.toPoints_comp]
  exact pointEquiv_natural F L d n lam hn hLang K hquad e z hgraph A hDescent B g _

end Feit.SourceUnitaryLowerCoordinatePointsR7
