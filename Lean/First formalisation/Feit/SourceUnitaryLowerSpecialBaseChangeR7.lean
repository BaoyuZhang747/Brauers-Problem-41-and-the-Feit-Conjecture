import Feit.SourceUnitaryLowerSpecialPointsR7
import Feit.TowerAlgHomRepresentabilityR7

/-! The actual coordinate isomorphism obtained from the genuine natural
lower-unitary point equivalence. Its point and matrix diagrams retain the
original quadratic embedding, source reindexing and SAME Lang solution. -/

noncomputable section
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerSpecialBaseChangeR7

private theorem represented_precompose (F L R S : Type) [CommRing F] [CommRing L]
    [Algebra F L] [CommRing R] [Algebra F R] [Algebra L R] [IsScalarTower F L R]
    [CommRing S] [Algebra F S] [Algebra L S] [IsScalarTower F L S]
    (E : ∀ (A : Type) [CommRing A] [Algebra F A] [Algebra L A] [IsScalarTower F L A],
      (R →ₐ[L] A) ≃ (S →ₐ[L] A))
    (hE : ∀ (A B : Type) [CommRing A] [Algebra F A] [Algebra L A] [IsScalarTower F L A]
      [CommRing B] [Algebra F B] [Algebra L B] [IsScalarTower F L B]
      (f : R →ₐ[L] A) (g : A →ₐ[L] B), E B (g.comp f)=g.comp (E A f))
    (A : Type) [CommRing A] [Algebra F A] [Algebra L A] [IsScalarTower F L A]
    (f : S →ₐ[L] A) :
    E A (f.comp (TowerAlgHomRepresentabilityR7.equiv F L R S E hE).toAlgHom)=f := by
  rw [hE]
  change f.comp (E S ((E S).symm (AlgHom.id L S)))=f
  rw [Equiv.apply_symm_apply]
  rfl

open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 SourceUnitaryLowerTensorComparisonR7
open SourceUnitaryLowerSpecialPointsR7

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
local notation "R₀" => RationalRing F L d n lam hn hLang K hquad e z hgraph
local notation "R" => BaseRing F L d n lam hn hLang K hquad e z hgraph
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J W

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

def equiv : R ≃ₐ[L] S :=
  TowerAlgHomRepresentabilityR7.equiv F L R S
    (fun A _ _ _ _ => homEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent)
    (fun A B _ _ _ _ _ _ _ _ f g =>
      homEquiv_natural F L d n lam hn hLang K hquad e z hgraph A hDescent B f g)

theorem homEquiv_equiv :
    homEquiv F L d n lam hn hLang K hquad e z hgraph S hDescent
      (equiv F L d n lam hn hLang K hquad e z hgraph hDescent).toAlgHom=AlgHom.id L S := by
  change (homEquiv F L d n lam hn hLang K hquad e z hgraph S hDescent)
    ((homEquiv F L d n lam hn hLang K hquad e z hgraph S hDescent).symm _)=_
  exact Equiv.apply_symm_apply _ _

variable (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

theorem homEquiv_precompose (f : S →ₐ[L] A) :
    homEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent
      (f.comp (equiv F L d n lam hn hLang K hquad e z hgraph hDescent).toAlgHom)=f := by
  exact represented_precompose F L R S
    (fun T _ _ _ _ => homEquiv F L d n lam hn hLang K hquad e z hgraph T hDescent)
    (fun T V _ _ _ _ _ _ _ _ u v =>
      homEquiv_natural F L d n lam hn hLang K hquad e z hgraph T hDescent V u v) A f

theorem points_diagram (f : S →ₐ[L] A) :
    pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad B₀
        (restrict F L d n lam hn hLang K hquad e z hgraph A
          (f.comp (equiv F L d n lam hn hLang K hquad e z hgraph hDescent).toAlgHom)))=
    SpecialLinearCentralizerCoordinateR6.toSpecial L J W f := by
  rw [←homEquiv_points,homEquiv_precompose]

theorem source_coordinates (f : S →ₐ[L] A) :
    SourceUnitaryTensorGraphR7.coordinates F L d n lam hn hLang K hquad e A
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad B₀
        (restrict F L d n lam hn hLang K hquad e z hgraph A
          (f.comp (equiv F L d n lam hn hLang K hquad e z hgraph hDescent).toAlgHom))).val.val=
      SpecialLinearGroup.toGL (SpecialLinearCentralizerCoordinateR6.toSpecial L J W f).val := by
  have hp := points_diagram F L d n lam hn hLang K hquad e z hgraph hDescent A f
  have hi := pointEquiv_inclusion F L d n lam hn hLang K hquad e z hgraph A hDescent
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad B₀
      (restrict F L d n lam hn hLang K hquad e z hgraph A
        (f.comp (equiv F L d n lam hn hLang K hquad e z hgraph hDescent).toAlgHom)))
  exact (congrArg Subtype.val hi).symm.trans
    (congrArg (fun g : SpecialLinearWeightBlocksR6.specialCentralizer J W A => SpecialLinearGroup.toGL g.val) hp)

theorem matrix_diagram (f : S →ₐ[L] A) :
    QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad B₀
        (restrict F L d n lam hn hLang K hquad e z hgraph A
          (f.comp (equiv F L d n lam hn hLang K hquad e z hgraph hDescent).toAlgHom))).val.val=
    SourceUnitaryTensorGraphR7.mappedSolution F L d n lam hn hLang A *
      SourceUnitaryTensorGraphR7.reindexA F L d n lam A
        (SpecialLinearGroup.toGL (SpecialLinearCentralizerCoordinateR6.toSpecial L J W f).val) *
      (SourceUnitaryTensorGraphR7.mappedSolution F L d n lam hn hLang A)⁻¹ := by
  rw [←SourceUnitaryTensorGraphR7.forward_coordinates F L d n lam hn hLang K hquad e A,
    source_coordinates F L d n lam hn hLang K hquad e z hgraph hDescent A f,
    SourceUnitaryTensorGraphR7.forward_apply F L d n lam hn hLang A]

end Feit.SourceUnitaryLowerSpecialBaseChangeR7
