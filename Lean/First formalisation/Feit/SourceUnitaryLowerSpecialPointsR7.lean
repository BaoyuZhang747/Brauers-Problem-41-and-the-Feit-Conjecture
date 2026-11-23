import Feit.SourceUnitaryLowerCoordinatePointsR7
import Feit.QuadraticUnitarySubalgebraSpecialCoordinateR7
import Feit.SpecialLinearCentralizerCoordinateR6

/-! Restriction of the genuine SAME-h lower unitary point comparison to
determinant one, on every commutative splitting-field algebra. Both actual
ambient inclusions and the original quadratic determinant are retained. -/

noncomputable section
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerSpecialPointsR7
attribute [local instance] Algebra.TensorProduct.rightAlgebra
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


abbrev RationalRing := QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing (Fin n) F K hquad B₀
instance rationalCommRing : CommRing (RationalRing F L d n lam hn hLang K hquad e z hgraph) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing (Fin n) F K hquad B₀))
abbrev BaseRing := L ⊗[F] RationalRing F L d n lam hn hLang K hquad e z hgraph
instance baseCommRing : CommRing (BaseRing F L d n lam hn hLang K hquad e z hgraph) :=
  inferInstanceAs (CommRing (L ⊗[F] RationalRing F L d n lam hn hLang K hquad e z hgraph))

variable (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

def restrict (f : BaseRing F L d n lam hn hLang K hquad e z hgraph →ₐ[L] A) :
    RationalRing F L d n lam hn hLang K hquad e z hgraph →ₐ[F] A :=
  (AlgHom.liftEquiv F L (RationalRing F L d n lam hn hLang K hquad e z hgraph) A).symm f

theorem coordinates_det (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    GeneralLinearGroup.det (SourceUnitaryTensorGraphR7.coordinates F L d n lam hn hLang K hquad e A g)=
      GeneralLinearGroup.det (QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A g) := by
  apply Units.ext
  change Matrix.det (Matrix.reindex (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
    (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
      ((SourceUnitaryTensorGraphR7.mappedSolution F L d n lam hn hLang A).inv *
        (QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A g).val *
          (SourceUnitaryTensorGraphR7.mappedSolution F L d n lam hn hLang A).val))=_
  rw [Matrix.det_reindex_self]
  exact Matrix.det_units_conj (SourceUnitaryTensorGraphR7.mappedSolution F L d n lam hn hLang A)⁻¹ _

theorem coordinates_det_one_iff (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    GeneralLinearGroup.det (SourceUnitaryTensorGraphR7.coordinates F L d n lam hn hLang K hquad e A g)=1 ↔
      GeneralLinearGroup.det g.val=1 := by
  rw [coordinates_det]
  let s := QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A
  have hp := QuadraticSplitUnitaryCoordinatesR7.determinant_pair (Fin n) F K hquad L e A g
  constructor
  · intro hd
    apply (Units.map_injective (f := s.toMonoidHom) s.injective)
    apply MulEquiv.prodUnits.injective
    change MulEquiv.prodUnits (Units.map s.toMonoidHom (GeneralLinearGroup.det g.val))=
      MulEquiv.prodUnits (Units.map s.toMonoidHom 1)
    rw [hp,hd]
    simp
  · intro hd
    rw [hd,map_one,map_one] at hp
    exact (congrArg Prod.fst hp).symm

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

local notation "P" => QuadraticUnitarySubalgebraSpecialR7.points (Fin n) F K hquad B₀ A
local notation "U" => SourceUnitaryLowerCoordinatePointsR7.pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent
local notation "inc" => QuadraticUnitarySubalgebraSpecialR7.inclusion (Fin n) F K hquad B₀ A
local notation "jinc" => GeneralLinearCentralizerDeterminantR6.specialInclusion J W A

def pointMap : P →* SpecialLinearWeightBlocksR6.specialCentralizer J W A where
  toFun g :=
    let c := U (inc g)
    let s : SpecialLinearGroup J A := ⟨c.val.val,congrArg Units.val
      ((coordinates_det_one_iff F L d n lam hn hLang K hquad e A g.val.val).mpr g.val.property)⟩
    ⟨s,by
      change SpecialLinearGroup.toGL s∈GeneralLinearWeightCentralizerR6.centralizer J W A
      have hc : SpecialLinearGroup.toGL s=c.val := Units.ext rfl
      rw [hc]
      exact c.property⟩
  map_one' := by
    apply Subtype.ext
    apply SpecialLinearGroup.toGL_injective
    apply Units.ext
    exact congrArg (fun x : GeneralLinearWeightCentralizerR6.centralizer J W A => x.val.val)
      (map_one ((U).toMonoidHom.comp inc))
  map_mul' g k := by
    apply Subtype.ext
    apply SpecialLinearGroup.toGL_injective
    apply Units.ext
    exact congrArg (fun x : GeneralLinearWeightCentralizerR6.centralizer J W A => x.val.val)
      (map_mul ((U).toMonoidHom.comp inc) g k)

theorem pointMap_inclusion (g : P) :
    jinc (pointMap F L d n lam hn hLang K hquad e z hgraph A hDescent g)=U (inc g) :=
  Subtype.ext (Units.ext rfl)

theorem pointMap_bijective : Function.Bijective
    (pointMap F L d n lam hn hLang K hquad e z hgraph A hDescent) := by
  constructor
  · intro g k hg
    apply QuadraticUnitarySubalgebraSpecialR7.inclusion_injective (Fin n) F K hquad B₀ A
    apply (U).injective
    exact (pointMap_inclusion F L d n lam hn hLang K hquad e z hgraph A hDescent g).symm.trans
      ((congrArg jinc hg).trans (pointMap_inclusion F L d n lam hn hLang K hquad e z hgraph A hDescent k))
  · intro g
    let c := (U).symm (jinc g)
    have hc : GeneralLinearGroup.det c.val.val=1 := by
      apply (coordinates_det_one_iff F L d n lam hn hLang K hquad e A c.val).mp
      have hv := congrArg (fun x : GeneralLinearWeightCentralizerR6.centralizer J W A =>
        GeneralLinearGroup.det x.val) ((U).apply_symm_apply (jinc g))
      exact hv.trans (Units.ext g.val.property)
    let s : P := ⟨⟨c.val,hc⟩,c.property⟩
    refine ⟨s,?_⟩
    apply GeneralLinearCentralizerDeterminantR6.specialInclusion_injective J W A
    exact (pointMap_inclusion F L d n lam hn hLang K hquad e z hgraph A hDescent s).trans
      ((U).apply_symm_apply (jinc g))

def pointEquiv : P ≃* SpecialLinearWeightBlocksR6.specialCentralizer J W A :=
  MulEquiv.ofBijective (pointMap F L d n lam hn hLang K hquad e z hgraph A hDescent)
    (pointMap_bijective F L d n lam hn hLang K hquad e z hgraph A hDescent)

theorem pointEquiv_inclusion (g : P) :
    jinc (pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent g)=U (inc g) :=
  pointMap_inclusion F L d n lam hn hLang K hquad e z hgraph A hDescent g

def homEquiv : (BaseRing F L d n lam hn hLang K hquad e z hgraph →ₐ[L] A) ≃
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L J W →ₐ[L] A) :=
  (((AlgHom.liftEquiv F L (RationalRing F L d n lam hn hLang K hquad e z hgraph) A).symm.trans
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.coordinateEquiv (Fin n) F K hquad B₀)).trans
    (pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent).toEquiv).trans
    (SpecialLinearCentralizerCoordinateR6.coordinateEquiv L J W).symm

theorem homEquiv_points (f : BaseRing F L d n lam hn hLang K hquad e z hgraph →ₐ[L] A) :
    SpecialLinearCentralizerCoordinateR6.toSpecial L J W
      (homEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent f)=
    pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad B₀
        (restrict F L d n lam hn hLang K hquad e z hgraph A f)) :=
  SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial L J W _

variable (B : Type) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]

theorem restrict_comp (f : BaseRing F L d n lam hn hLang K hquad e z hgraph →ₐ[L] A)
    (g : A →ₐ[L] B) :
    restrict F L d n lam hn hLang K hquad e z hgraph B (g.comp f)=
      (g.restrictScalars F).comp (restrict F L d n lam hn hLang K hquad e z hgraph A f) := by
  ext x
  rfl

theorem pointEquiv_natural (f : A →ₐ[L] B) (g : P) :
    pointEquiv F L d n lam hn hLang K hquad e z hgraph B hDescent
      (QuadraticUnitarySubalgebraSpecialR7.map (Fin n) F K hquad B₀ A B (f.restrictScalars F) g)=
    SpecialLinearWeightBlocksR6.specialMap J W f.toRingHom
      (pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent g) := by
  apply GeneralLinearCentralizerDeterminantR6.specialInclusion_injective J W B
  rw [pointEquiv_inclusion,QuadraticUnitarySubalgebraSpecialR7.inclusion_map]
  have h := SourceUnitaryLowerCoordinatePointsR7.pointEquiv_natural
    F L d n lam hn hLang K hquad e z hgraph A hDescent B f (inc g)
  refine h.trans ?_
  apply Subtype.ext
  apply Units.ext
  have hi := congrArg (fun x : GeneralLinearWeightCentralizerR6.centralizer J W A => x.val.val)
    (pointEquiv_inclusion F L d n lam hn hLang K hquad e z hgraph A hDescent g)
  exact congrArg (Matrix.map · f.toRingHom) hi.symm

theorem homEquiv_natural (f : BaseRing F L d n lam hn hLang K hquad e z hgraph →ₐ[L] A)
    (g : A →ₐ[L] B) :
    homEquiv F L d n lam hn hLang K hquad e z hgraph B hDescent (g.comp f)=
      g.comp (homEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent f) := by
  apply (SpecialLinearCentralizerCoordinateR6.coordinateEquiv L J W).injective
  change SpecialLinearCentralizerCoordinateR6.toSpecial L J W _=
    SpecialLinearCentralizerCoordinateR6.toSpecial L J W _
  rw [homEquiv_points,SpecialLinearCentralizerCoordinateR6.toSpecial_comp,
    homEquiv_points,restrict_comp,QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial_comp]
  exact pointEquiv_natural F L d n lam hn hLang K hquad e z hgraph A hDescent B g _

end Feit.SourceUnitaryLowerSpecialPointsR7
