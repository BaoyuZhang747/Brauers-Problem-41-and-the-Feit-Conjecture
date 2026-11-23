import Feit.QuadraticSpecialUnitarySplitPointsR7
import Feit.QuadraticUnitarySubalgebraSplitR7
import Feit.SourceUnitaryRationalAdjointR7
import Feit.SourceUnitaryAlgebraBaseChangeR7
import Feit.ConjugateWeightBaseChangeR7

/-! The original quadratic lower group for ANY Frobenius-stable equality
partition splits to the SAME conjugated determinant-one block group.
The actual Lang matrix, quadratic embedding and descended K-algebra are
retained on every commutative test algebra, including nonreduced algebras.
No graph-selected label or subgroup-comparison premise is required. -/
noncomputable section
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryWeightSplitPointsR8
attribute [local instance] Algebra.TensorProduct.rightAlgebra
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryRationalAlgebraR7 SourceUnitaryLangDescentR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
local notation "W" => standardWeights F L d n lam w
local notation "E" => algebra F L d n lam hn hLang K e w
local notation "H" => solution F L d n lam hn hLang

abbrev RationalRing := QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing (Fin n) F K hquad E
local instance lowerCommRing : CommRing
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing (Fin n) F K hquad E) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.AmbientRing (Fin n) F K hquad ⧸
    QuadraticUnitarySubalgebraCoordinateR7.equationIdeal (Fin n) F K hquad E))
instance rationalCommRing : CommRing (RationalRing F L d n lam hn hLang K hquad e w) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing (Fin n) F K hquad E ⧸
    QuadraticUnitarySubalgebraSpecialCoordinateR7.determinantIdeal (Fin n) F K hquad E))
abbrev BaseRing := L ⊗[F] RationalRing F L d n lam hn hLang K hquad e w
instance baseCommRing : CommRing (BaseRing F L d n lam hn hLang K hquad e w) :=
  inferInstanceAs (CommRing (L ⊗[F] RationalRing F L d n lam hn hLang K hquad e w))

variable (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

def restrict (f : BaseRing F L d n lam hn hLang K hquad e w →ₐ[L] A) :
    RationalRing F L d n lam hn hLang K hquad e w →ₐ[F] A :=
  (AlgHom.liftEquiv F L (RationalRing F L d n lam hn hLang K hquad e w) A).symm f

def ambientEquiv : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A ≃*
    SpecialLinearGroup (Fin n) A :=
  (QuadraticSplitUnitaryCoordinatesR7.specialEquiv (Fin n) F K hquad L e A).trans
    (SpecialLinearConjugateCoordinatesR7.conjugation (Fin n) A
      (GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) H A)⁻¹)

theorem ambientEquiv_toGL (g : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :
    SpecialLinearGroup.toGL (ambientEquiv F L d n lam hn hLang K hquad e A g)=
      (GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) H A)⁻¹ *
        QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A g.val *
          GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) H A := by
  rw [ambientEquiv,MulEquiv.trans_apply,SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    QuadraticSplitUnitaryCoordinatesR7.specialEquiv_toGL,inv_inv]

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

include hw hDescent in
theorem mem_points_iff (g : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :
    g∈QuadraticUnitarySubalgebraSpecialR7.points (Fin n) F K hquad E A ↔
      ambientEquiv F L d n lam hn hLang K hquad e A g ∈
        SpecialLinearWeightBlocksR6.specialCentralizer (Fin n) W A := by
  letI : Algebra K A := Algebra.compHom A e.toRingHom
  change g.val∈QuadraticUnitarySubalgebraPointsR7.points (Fin n) F K hquad E A ↔
    SpecialLinearGroup.toGL (ambientEquiv F L d n lam hn hLang K hquad e A g)∈
      GeneralLinearWeightCentralizerR6.centralizer (Fin n) W A
  rw [QuadraticUnitarySubalgebraSplitR7.mem_points_iff (Fin n) F K hquad L e A E
    (SourceUnitaryRationalAdjointR7.algebra_adjoint F L d n lam hn hLang K hquad e w hw),
    SourceUnitaryAlgebraBaseChangeR7.unit_points_eq F L d n lam hn hLang K hquad e hDescent A w hw,
    ConjugateWeightBaseChangeR7.unit_points_iff,ambientEquiv_toGL]
  rfl

def pointEquiv : QuadraticUnitarySubalgebraSpecialR7.points (Fin n) F K hquad E A ≃*
    SpecialLinearWeightBlocksR6.specialCentralizer (Fin n) W A where
  toFun g := ⟨ambientEquiv F L d n lam hn hLang K hquad e A g.val,
    (mem_points_iff F L d n lam hn hLang K hquad e w hw A hDescent g.val).mp g.property⟩
  invFun g := ⟨(ambientEquiv F L d n lam hn hLang K hquad e A).symm g.val,by
    apply (mem_points_iff F L d n lam hn hLang K hquad e w hw A hDescent _).mpr
    rw [MulEquiv.apply_symm_apply]
    exact g.property⟩
  left_inv g := Subtype.ext ((ambientEquiv F L d n lam hn hLang K hquad e A).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((ambientEquiv F L d n lam hn hLang K hquad e A).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext (map_mul _ g.val k.val)

theorem pointEquiv_val (g : QuadraticUnitarySubalgebraSpecialR7.points (Fin n) F K hquad E A) :
    (pointEquiv F L d n lam hn hLang K hquad e w hw A hDescent g).val=
      ambientEquiv F L d n lam hn hLang K hquad e A g.val := rfl

def homEquiv : (BaseRing F L d n lam hn hLang K hquad e w →ₐ[L] A) ≃
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L (Fin n) W →ₐ[L] A) :=
  (((AlgHom.liftEquiv F L (RationalRing F L d n lam hn hLang K hquad e w) A).symm.trans
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.coordinateEquiv (Fin n) F K hquad E)).trans
    (pointEquiv F L d n lam hn hLang K hquad e w hw A hDescent).toEquiv).trans
    (SpecialLinearCentralizerCoordinateR6.coordinateEquiv L (Fin n) W).symm

theorem homEquiv_points (f : BaseRing F L d n lam hn hLang K hquad e w →ₐ[L] A) :
    SpecialLinearCentralizerCoordinateR6.toSpecial L (Fin n) W
      (homEquiv F L d n lam hn hLang K hquad e w hw A hDescent f)=
    pointEquiv F L d n lam hn hLang K hquad e w hw A hDescent
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad E
        (restrict F L d n lam hn hLang K hquad e w A f)) :=
  SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial L (Fin n) W _

variable (B : Type) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]

theorem restrict_comp (f : BaseRing F L d n lam hn hLang K hquad e w →ₐ[L] A) (g : A →ₐ[L] B) :
    restrict F L d n lam hn hLang K hquad e w B (g.comp f)=
      (g.restrictScalars F).comp (restrict F L d n lam hn hLang K hquad e w A f) := by
  ext x
  rfl

theorem ambientEquiv_natural (f : A →ₐ[L] B)
    (g : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :
    ambientEquiv F L d n lam hn hLang K hquad e B
      (QuadraticSplitUnitaryCoordinatesR7.specialMap (Fin n) F K hquad L A B f g)=
    SpecialLinearGroup.map f.toRingHom (ambientEquiv F L d n lam hn hLang K hquad e A g) := by
  change SpecialLinearConjugateCoordinatesR7.conjugation (Fin n) B
    (GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) H B)⁻¹
    (QuadraticSplitUnitaryCoordinatesR7.specialEquiv (Fin n) F K hquad L e B
      (QuadraticSplitUnitaryCoordinatesR7.specialMap (Fin n) F K hquad L A B f g))=_
  rw [QuadraticSplitUnitaryCoordinatesR7.specialEquiv_natural]
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (SpecialLinearConjugateCoordinatesR7.conjugation (Fin n) B
    (GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) H B)⁻¹
    (SpecialLinearGroup.map f.toRingHom
      (QuadraticSplitUnitaryCoordinatesR7.specialEquiv (Fin n) F K hquad L e A g)))=
    SpecialLinearGroup.toGL (SpecialLinearGroup.map f.toRingHom
      (SpecialLinearConjugateCoordinatesR7.conjugation (Fin n) A
        (GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) H A)⁻¹
        (QuadraticSplitUnitaryCoordinatesR7.specialEquiv (Fin n) F K hquad L e A g)))
  rw [SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    SpecialLinearConjugateCoordinatesR7.toGL_map,
    SpecialLinearConjugateCoordinatesR7.toGL_map,
    SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    map_mul,map_mul,map_inv,inv_inv,inv_inv,
    GeneralLinearInnerSchemeR7.baseMatrix_natural]

theorem pointEquiv_natural (f : A →ₐ[L] B)
    (g : QuadraticUnitarySubalgebraSpecialR7.points (Fin n) F K hquad E A) :
    pointEquiv F L d n lam hn hLang K hquad e w hw B hDescent
      (QuadraticUnitarySubalgebraSpecialR7.map (Fin n) F K hquad E A B (f.restrictScalars F) g)=
    SpecialLinearWeightBlocksR6.specialMap (Fin n) W f.toRingHom
      (pointEquiv F L d n lam hn hLang K hquad e w hw A hDescent g) := by
  apply Subtype.ext
  exact ambientEquiv_natural F L d n lam hn hLang K hquad e A B f g.val

theorem homEquiv_natural (f : BaseRing F L d n lam hn hLang K hquad e w →ₐ[L] A)
    (g : A →ₐ[L] B) :
    homEquiv F L d n lam hn hLang K hquad e w hw B hDescent (g.comp f)=
      g.comp (homEquiv F L d n lam hn hLang K hquad e w hw A hDescent f) := by
  apply (SpecialLinearCentralizerCoordinateR6.coordinateEquiv L (Fin n) W).injective
  change SpecialLinearCentralizerCoordinateR6.toSpecial L (Fin n) W _=
    SpecialLinearCentralizerCoordinateR6.toSpecial L (Fin n) W _
  rw [homEquiv_points,SpecialLinearCentralizerCoordinateR6.toSpecial_comp,
    homEquiv_points,restrict_comp,QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial_comp]
  exact pointEquiv_natural F L d n lam hn hLang K hquad e w hw A hDescent B g _

end Feit.SourceUnitaryWeightSplitPointsR8
