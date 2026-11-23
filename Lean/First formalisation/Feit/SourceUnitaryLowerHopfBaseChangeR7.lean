import Feit.SourceUnitaryLowerCoordinateBaseChangeR7
import Feit.QuadraticUnitarySubalgebraHopfR7
import Feit.GeneralLinearCentralizerHopfR6
import Feit.ScalarExtensionBialgebraMapR7

/-! The original lower-unitary coordinate comparison preserves the genuine
scalar-extended Hopf law. The counit and multiplication squares follow from
the proved multiplicative point equivalence, with no compatibility premise. -/

noncomputable section
open scoped Classical TensorProduct
open Bialgebra
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerHopfBaseChangeR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 SourceUnitaryLowerTensorComparisonR7
open ScalarExtensionBialgebraMapR7

section Generic
variable (I F K : Type) [Fintype I] [DecidableEq I] [Field F] [Finite F]
    [Field K] [Algebra F K] (hquad : Module.finrank F K=2)
    (B : Subalgebra K (Matrix I I K))
local notation "R₁" => QuadraticUnitarySubalgebraCoordinateR7.CoordinateRing I F K hquad B
local instance genericCommRing : CommRing R₁ :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.AmbientRing I F K hquad ⧸
    QuadraticUnitarySubalgebraCoordinateR7.equationIdeal I F K hquad B))
local instance genericTensorCommRing : CommRing (R₁ ⊗[F] R₁) :=
  Algebra.TensorProduct.instCommRing (R := F) (A := R₁) (B := R₁)

private theorem source_map_points
    {A C : Type} [CommRing A] [Algebra F A] [CommRing C] [Algebra F C]
    (f : A →ₐ[F] C) (p : R₁ →ₐ[F] A) (q : R₁ →ₐ[F] C) (hp : f.comp p=q) :
    QuadraticUnitarySubalgebraPointsR7.map I F K hquad B A C f
      (QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad B p)=
      QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad B q :=
  (QuadraticUnitarySubalgebraCoordinateR7.toPoints_comp I F K hquad B
    (A := A) (B := C) p f).symm.trans
      (congrArg (QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad B (A := C)) hp)

private theorem source_comul_points
    {A : Type} [CommRing A] [Algebra F A]
    (f : QuadraticUnitarySubalgebraCoordinateR7.CoordinateRing I F K hquad B ⊗[F]
      QuadraticUnitarySubalgebraCoordinateR7.CoordinateRing I F K hquad B →ₐ[F] A) :
    QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad B
      (f.comp (comulAlgHom F (QuadraticUnitarySubalgebraCoordinateR7.CoordinateRing I F K hquad B)))=
    QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad B
      (f.comp Algebra.TensorProduct.includeLeft) *
    QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad B
      (f.comp Algebra.TensorProduct.includeRight) := by
  let t := QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad B (A := R₁ ⊗[F] R₁)
  let m := QuadraticUnitarySubalgebraPointsR7.map I F K hquad B (R₁ ⊗[F] R₁) A f
  have hc : t (comulAlgHom F R₁)=t Algebra.TensorProduct.includeLeft*t Algebra.TensorProduct.includeRight :=
    (congrArg t (QuadraticUnitarySubalgebraHopfR7.comul_eq I F K hquad B)).trans
      (QuadraticUnitarySubalgebraCoordinateR7.toPoints_fromPoints I F K hquad B _)
  have hl := source_map_points I F K hquad B f
    (Algebra.TensorProduct.includeLeft : R₁ →ₐ[F] R₁ ⊗[F] R₁)
    (f.comp Algebra.TensorProduct.includeLeft) rfl
  have hr := source_map_points I F K hquad B f
    (Algebra.TensorProduct.includeRight : R₁ →ₐ[F] R₁ ⊗[F] R₁)
    (f.comp Algebra.TensorProduct.includeRight) rfl
  exact (QuadraticUnitarySubalgebraCoordinateR7.toPoints_comp I F K hquad B
    (A := R₁ ⊗[F] R₁) (B := A) (comulAlgHom F R₁) f).trans
      ((congrArg m hc).trans ((map_mul m _ _).trans (congrArg₂ (·*·) hl hr)))
end Generic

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
local notation "R" => SourceUnitaryLowerCoordinatePointsR7.RationalRing F L d n lam hn hLang K hquad e z hgraph
local notation "S" => GeneralLinearCentralizerCoordinateR6.CentralizerRing L J W

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))
local notation "E" => SourceUnitaryLowerCoordinateBaseChangeR7.equiv F L d n lam hn hLang K hquad e z hgraph hDescent

@[reducible] local instance sourceCommRing : CommRing R :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.CoordinateRing (Fin n) F K hquad B₀))
@[reducible] local instance sourceHopf : HopfAlgebra F R :=
  QuadraticUnitarySubalgebraHopfR7.coordinateHopf (Fin n) F K hquad B₀
@[reducible] local instance targetCommRing : CommRing S :=
  inferInstanceAs (CommRing (GeneralLinearCentralizerCoordinateR6.CentralizerRing L J W))
@[reducible] local instance targetHopf : HopfAlgebra L S :=
  GeneralLinearCentralizerHopfR6.coordinateHopf L J W
@[reducible] local instance tensorHopf : HopfAlgebra L (L ⊗[F] R) := inferInstance
local instance targetTower : IsScalarTower F L S := inferInstance

theorem counit_square : restriction F L R L ((counitAlgHom L S).comp (E).toAlgHom)=
    (Algebra.ofId F L).comp (counitAlgHom F R) := by
  apply (QuadraticUnitarySubalgebraCoordinateR7.coordinateEquiv (Fin n) F K hquad B₀).injective
  apply (SourceUnitaryLowerCoordinatePointsR7.pointEquiv F L d n lam hn hLang K hquad e z hgraph L hDescent).injective
  change SourceUnitaryLowerCoordinatePointsR7.pointEquiv F L d n lam hn hLang K hquad e z hgraph L hDescent
    (QuadraticUnitarySubalgebraCoordinateR7.toPoints (Fin n) F K hquad B₀
      (SourceUnitaryLowerCoordinatePointsR7.restrict F L d n lam hn hLang K hquad e z hgraph L
        ((counitAlgHom L S).comp (E).toAlgHom)))=
    SourceUnitaryLowerCoordinatePointsR7.pointEquiv F L d n lam hn hLang K hquad e z hgraph L hDescent
      (QuadraticUnitarySubalgebraCoordinateR7.toPoints (Fin n) F K hquad B₀
        ((Algebra.ofId F L).comp (counitAlgHom F R)))
  rw [SourceUnitaryLowerCoordinateBaseChangeR7.points_diagram F L d n lam hn hLang K hquad e z hgraph hDescent L,
    QuadraticUnitarySubalgebraCoordinateR7.toPoints_comp (Fin n) F K hquad B₀ (A := F) (B := L),
    QuadraticUnitarySubalgebraHopfR7.counit_eq,
    QuadraticUnitarySubalgebraCoordinateR7.toPoints_fromPoints,map_one,map_one,
    GeneralLinearCentralizerHopfR6.counit_eq,
    GeneralLinearCentralizerCoordinateR6.toCentralizer_fromCentralizer]

set_option maxHeartbeats 800000 in
theorem comul_square : restriction F L R (S ⊗[L] S) ((comulAlgHom L S).comp (E).toAlgHom)=
    (pair F L R S (restriction F L R S (E).toAlgHom)).comp (comulAlgHom F R) := by
  let f0 := restriction F L R S (E).toAlgHom
  have hl : (pair F L R S f0).comp
      (Algebra.TensorProduct.includeLeft : R →ₐ[F] R ⊗[F] R)=
        restriction F L R (S ⊗[L] S)
          ((Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom) := by
    ext x
    change pair F L R S f0 (x ⊗ₜ[F] 1)=(E) (1 ⊗ₜ[F] x) ⊗ₜ[L] 1
    rw [pair_tmul]
    simp only [map_one]
    rfl
  have hr : (pair F L R S f0).comp
      (Algebra.TensorProduct.includeRight : R →ₐ[F] R ⊗[F] R)=
        restriction F L R (S ⊗[L] S)
          ((Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom) := by
    ext x
    change pair F L R S f0 (1 ⊗ₜ[F] x)=1 ⊗ₜ[L] (E) (1 ⊗ₜ[F] x)
    rw [pair_tmul]
    simp only [map_one]
    rfl
  apply (QuadraticUnitarySubalgebraCoordinateR7.coordinateEquiv (Fin n) F K hquad B₀).injective
  apply (SourceUnitaryLowerCoordinatePointsR7.pointEquiv F L d n lam hn hLang K hquad e z hgraph (S ⊗[L] S) hDescent).injective
  change SourceUnitaryLowerCoordinatePointsR7.pointEquiv F L d n lam hn hLang K hquad e z hgraph (S ⊗[L] S) hDescent
    (QuadraticUnitarySubalgebraCoordinateR7.toPoints (Fin n) F K hquad B₀
      (SourceUnitaryLowerCoordinatePointsR7.restrict F L d n lam hn hLang K hquad e z hgraph (S ⊗[L] S)
        ((comulAlgHom L S).comp (E).toAlgHom)))=
    SourceUnitaryLowerCoordinatePointsR7.pointEquiv F L d n lam hn hLang K hquad e z hgraph (S ⊗[L] S) hDescent
      (QuadraticUnitarySubalgebraCoordinateR7.toPoints (Fin n) F K hquad B₀
        ((pair F L R S f0).comp (comulAlgHom F R)))
  let p := SourceUnitaryLowerCoordinatePointsR7.pointEquiv F L d n lam hn hLang K hquad e z hgraph (S ⊗[L] S) hDescent
  let t := QuadraticUnitarySubalgebraCoordinateR7.toPoints (Fin n) F K hquad B₀ (A := S ⊗[L] S)
  let q := GeneralLinearCentralizerCoordinateR6.toCentralizer L J W (A := S ⊗[L] S)
  have hc : q (comulAlgHom L S)=q Algebra.TensorProduct.includeLeft * q Algebra.TensorProduct.includeRight := by
    exact (congrArg q (GeneralLinearCentralizerHopfR6.comul_eq L J W)).trans
      (GeneralLinearCentralizerCoordinateR6.toCentralizer_fromCentralizer L J W _)
  have hleft := SourceUnitaryLowerCoordinateBaseChangeR7.points_diagram F L d n lam hn hLang K hquad e z hgraph hDescent
    (S ⊗[L] S) (Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S)
  have hright := SourceUnitaryLowerCoordinateBaseChangeR7.points_diagram F L d n lam hn hLang K hquad e z hgraph hDescent
    (S ⊗[L] S) (Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S)
  have hsource : p (t ((pair F L R S f0).comp (comulAlgHom F R)))=
      p (t (restriction F L R (S ⊗[L] S) ((Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom))) *
      p (t (restriction F L R (S ⊗[L] S) ((Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom))) := by
    exact ((congrArg p (source_comul_points (Fin n) F K hquad B₀ (pair F L R S f0))).trans
      (map_mul p _ _)).trans
        (congrArg₂ (·*·) (congrArg (fun x => p (t x)) hl) (congrArg (fun x => p (t x)) hr))
  exact (SourceUnitaryLowerCoordinateBaseChangeR7.points_diagram F L d n lam hn hLang K hquad e z hgraph hDescent
    (S ⊗[L] S) (comulAlgHom L S)).trans
      (hc.trans ((congrArg₂ (·*·) hleft.symm hright.symm).trans hsource.symm))

def equiv : L ⊗[F] R ≃ₐc[L] S :=
  ScalarExtensionBialgebraMapR7.equiv F L R S E
    (counit_square F L d n lam hn hLang K hquad e z hgraph hDescent)
    (comul_square F L d n lam hn hLang K hquad e z hgraph hDescent)

theorem equiv_toAlgEquiv :
    (equiv F L d n lam hn hLang K hquad e z hgraph hDescent).toAlgEquiv=E := rfl

end Feit.SourceUnitaryLowerHopfBaseChangeR7
