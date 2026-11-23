import Feit.SourceUnitaryWeightSplitPointsR8
import Feit.TowerAlgHomRepresentabilityR7
import Feit.QuadraticUnitarySubalgebraSpecialHopfR7
import Feit.SpecialLinearCentralizerHopfR6
import Feit.ScalarExtensionBialgebraMapR7

/-! The actual arbitrary-weight unitary point comparison determines a
coordinate algebra isomorphism and preserves the genuine Hopf operations.
Counit and multiplication compatibility follow from the constructed natural
point MulEquiv; none is supplied as a comparison hypothesis. -/
noncomputable section
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryWeightSplitCoordinatesR8.AlgebraPart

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
open ScalarLabelWeightedSupportR6
open SourceUnitaryWeightSplitPointsR8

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
local notation "J" => Fin n
local notation "W" => SourceUnitaryRationalAlgebraR7.standardWeights F L d n lam w
local notation "B₀" => SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e w
local notation "R₀" => RationalRing F L d n lam hn hLang K hquad e w
local instance baseTower : IsScalarTower F L
    (BaseRing F L d n lam hn hLang K hquad e w) :=
  TensorProduct.isScalarTower_left (R := F) (M := L)
    (N := RationalRing F L d n lam hn hLang K hquad e w) (R' := L) (R'₂ := F)
local notation "R" => BaseRing F L d n lam hn hLang K hquad e w
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J W

@[reducible] local instance rationalRing : CommRing R₀ :=
  SourceUnitaryWeightSplitPointsR8.rationalCommRing F L d n lam hn hLang K hquad e w
@[reducible] local instance baseRing : CommRing R :=
  SourceUnitaryWeightSplitPointsR8.baseCommRing F L d n lam hn hLang K hquad e w
@[reducible] local instance baseNonAssocSemiring : NonAssocSemiring R :=
  (SourceUnitaryWeightSplitPointsR8.baseCommRing F L d n lam hn hLang K hquad e w).toNonAssocSemiring
@[reducible] local instance targetRing : CommRing S :=
  inferInstanceAs (CommRing (SpecialLinearCentralizerCoordinateR6.SpecialRing L J W))

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

def equiv : R ≃ₐ[L] S :=
  TowerAlgHomRepresentabilityR7.equiv F L R S
    (fun A _ _ _ _ => homEquiv F L d n lam hn hLang K hquad e w hw A hDescent)
    (fun A B _ _ _ _ _ _ _ _ f g =>
      homEquiv_natural F L d n lam hn hLang K hquad e w hw A hDescent B f g)

theorem homEquiv_equiv :
    homEquiv F L d n lam hn hLang K hquad e w hw S hDescent
      (equiv F L d n lam hn hLang K hquad e w hw hDescent).toAlgHom=AlgHom.id L S := by
  change (homEquiv F L d n lam hn hLang K hquad e w hw S hDescent)
    ((homEquiv F L d n lam hn hLang K hquad e w hw S hDescent).symm _)=_
  exact Equiv.apply_symm_apply _ _

variable (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

theorem homEquiv_precompose (f : S →ₐ[L] A) :
    homEquiv F L d n lam hn hLang K hquad e w hw A hDescent
      (f.comp (equiv F L d n lam hn hLang K hquad e w hw hDescent).toAlgHom)=f := by
  exact represented_precompose F L R S
    (fun T _ _ _ _ => homEquiv F L d n lam hn hLang K hquad e w hw T hDescent)
    (fun T V _ _ _ _ _ _ _ _ u v =>
      homEquiv_natural F L d n lam hn hLang K hquad e w hw T hDescent V u v) A f

theorem points_diagram (f : S →ₐ[L] A) :
    pointEquiv F L d n lam hn hLang K hquad e w hw A hDescent
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad B₀
        (restrict F L d n lam hn hLang K hquad e w A
          (f.comp (equiv F L d n lam hn hLang K hquad e w hw hDescent).toAlgHom)))=
    SpecialLinearCentralizerCoordinateR6.toSpecial L J W f := by
  rw [←homEquiv_points,homEquiv_precompose]

end Feit.SourceUnitaryWeightSplitCoordinatesR8.AlgebraPart

noncomputable section
open scoped Classical TensorProduct
open Bialgebra
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryWeightSplitCoordinatesR8.HopfPart
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6
open ScalarExtensionBialgebraMapR7

section Generic
variable (I F K : Type) [Fintype I] [DecidableEq I] [Field F] [Finite F]
    [Field K] [Algebra F K] (hquad : Module.finrank F K=2)
    (B : Subalgebra K (Matrix I I K))
local notation "R₁" => QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing I F K hquad B
local instance genericLowerCommRing : CommRing
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing I F K hquad B) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.AmbientRing I F K hquad ⧸
    QuadraticUnitarySubalgebraCoordinateR7.equationIdeal I F K hquad B))
local instance genericCommRing : CommRing R₁ :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing I F K hquad B ⧸
    QuadraticUnitarySubalgebraSpecialCoordinateR7.determinantIdeal I F K hquad B))
local instance genericTensorCommRing : CommRing (R₁ ⊗[F] R₁) :=
  Algebra.TensorProduct.instCommRing (R := F) (A := R₁) (B := R₁)

private theorem source_map_points
    {A C : Type} [CommRing A] [Algebra F A] [CommRing C] [Algebra F C]
    (f : A →ₐ[F] C) (p : R₁ →ₐ[F] A) (q : R₁ →ₐ[F] C) (hp : f.comp p=q) :
    QuadraticUnitarySubalgebraSpecialR7.map I F K hquad B A C f
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad B p)=
      QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad B q :=
  (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial_comp I F K hquad B
    (A := A) (B := C) p f).symm.trans
      (congrArg (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad B (A := C)) hp)

private theorem source_comul_points
    {A : Type} [CommRing A] [Algebra F A]
    (f : QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing I F K hquad B ⊗[F]
      QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing I F K hquad B →ₐ[F] A) :
    QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad B
      (f.comp (comulAlgHom F (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing I F K hquad B)))=
    QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad B
      (f.comp Algebra.TensorProduct.includeLeft) *
    QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad B
      (f.comp Algebra.TensorProduct.includeRight) := by
  let t := QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad B (A := R₁ ⊗[F] R₁)
  let m := QuadraticUnitarySubalgebraSpecialR7.map I F K hquad B (R₁ ⊗[F] R₁) A f
  have hc : t (comulAlgHom F R₁)=t Algebra.TensorProduct.includeLeft*t Algebra.TensorProduct.includeRight :=
    (congrArg t (QuadraticUnitarySubalgebraSpecialHopfR7.comul_eq I F K hquad B)).trans
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial_fromSpecial I F K hquad B _)
  have hl := source_map_points I F K hquad B f
    (Algebra.TensorProduct.includeLeft : R₁ →ₐ[F] R₁ ⊗[F] R₁)
    (f.comp Algebra.TensorProduct.includeLeft) rfl
  have hr := source_map_points I F K hquad B f
    (Algebra.TensorProduct.includeRight : R₁ →ₐ[F] R₁ ⊗[F] R₁)
    (f.comp Algebra.TensorProduct.includeRight) rfl
  exact (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial_comp I F K hquad B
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
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
local notation "J" => Fin n
local notation "W" => SourceUnitaryRationalAlgebraR7.standardWeights F L d n lam w
local notation "B₀" => SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e w
local notation "R" => SourceUnitaryWeightSplitPointsR8.RationalRing F L d n lam hn hLang K hquad e w
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J W

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))
local notation "E" => SourceUnitaryWeightSplitCoordinatesR8.AlgebraPart.equiv F L d n lam hn hLang K hquad e w hw hDescent

@[reducible] local instance sourceCommRing : CommRing R :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing (Fin n) F K hquad B₀))
@[reducible] local instance sourceHopf : HopfAlgebra F R :=
  QuadraticUnitarySubalgebraSpecialHopfR7.coordinateHopf (Fin n) F K hquad B₀
@[reducible] local instance targetCommRing : CommRing S :=
  inferInstanceAs (CommRing (SpecialLinearCentralizerCoordinateR6.SpecialRing L J W))
@[reducible] local instance targetHopf : HopfAlgebra L S :=
  SpecialLinearCentralizerHopfR6.coordinateHopf L J W
@[reducible] local instance tensorHopf : HopfAlgebra L (L ⊗[F] R) := inferInstance
local instance targetTower : IsScalarTower F L S := inferInstance

theorem counit_square : restriction F L R L ((counitAlgHom L S).comp (E).toAlgHom)=
    (Algebra.ofId F L).comp (counitAlgHom F R) := by
  apply (QuadraticUnitarySubalgebraSpecialCoordinateR7.coordinateEquiv (Fin n) F K hquad B₀).injective
  apply (SourceUnitaryWeightSplitPointsR8.pointEquiv F L d n lam hn hLang K hquad e w hw L hDescent).injective
  change SourceUnitaryWeightSplitPointsR8.pointEquiv F L d n lam hn hLang K hquad e w hw L hDescent
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad B₀
      (SourceUnitaryWeightSplitPointsR8.restrict F L d n lam hn hLang K hquad e w L
        ((counitAlgHom L S).comp (E).toAlgHom)))=
    SourceUnitaryWeightSplitPointsR8.pointEquiv F L d n lam hn hLang K hquad e w hw L hDescent
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad B₀
        ((Algebra.ofId F L).comp (counitAlgHom F R)))
  rw [SourceUnitaryWeightSplitCoordinatesR8.AlgebraPart.points_diagram F L d n lam hn hLang K hquad e w hw hDescent L,
    QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial_comp (Fin n) F K hquad B₀ (A := F) (B := L),
    QuadraticUnitarySubalgebraSpecialHopfR7.counit_eq,
    QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial_fromSpecial,map_one,map_one,
    SpecialLinearCentralizerHopfR6.counit_eq,
    SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial]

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
  apply (QuadraticUnitarySubalgebraSpecialCoordinateR7.coordinateEquiv (Fin n) F K hquad B₀).injective
  apply (SourceUnitaryWeightSplitPointsR8.pointEquiv F L d n lam hn hLang K hquad e w hw (S ⊗[L] S) hDescent).injective
  change SourceUnitaryWeightSplitPointsR8.pointEquiv F L d n lam hn hLang K hquad e w hw (S ⊗[L] S) hDescent
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad B₀
      (SourceUnitaryWeightSplitPointsR8.restrict F L d n lam hn hLang K hquad e w (S ⊗[L] S)
        ((comulAlgHom L S).comp (E).toAlgHom)))=
    SourceUnitaryWeightSplitPointsR8.pointEquiv F L d n lam hn hLang K hquad e w hw (S ⊗[L] S) hDescent
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad B₀
        ((pair F L R S f0).comp (comulAlgHom F R)))
  let p := SourceUnitaryWeightSplitPointsR8.pointEquiv F L d n lam hn hLang K hquad e w hw (S ⊗[L] S) hDescent
  let t := QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial (Fin n) F K hquad B₀ (A := S ⊗[L] S)
  let q := SpecialLinearCentralizerCoordinateR6.toSpecial L J W (A := S ⊗[L] S)
  have hc : q (comulAlgHom L S)=q Algebra.TensorProduct.includeLeft * q Algebra.TensorProduct.includeRight := by
    exact (congrArg q (SpecialLinearCentralizerHopfR6.comul_eq L J W)).trans
      (SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial L J W _)
  have hleft := SourceUnitaryWeightSplitCoordinatesR8.AlgebraPart.points_diagram F L d n lam hn hLang K hquad e w hw hDescent
    (S ⊗[L] S) (Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S)
  have hright := SourceUnitaryWeightSplitCoordinatesR8.AlgebraPart.points_diagram F L d n lam hn hLang K hquad e w hw hDescent
    (S ⊗[L] S) (Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S)
  have hsource : p (t ((pair F L R S f0).comp (comulAlgHom F R)))=
      p (t (restriction F L R (S ⊗[L] S) ((Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom))) *
      p (t (restriction F L R (S ⊗[L] S) ((Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom))) := by
    exact ((congrArg p (source_comul_points (Fin n) F K hquad B₀ (pair F L R S f0))).trans
      (map_mul p _ _)).trans
        (congrArg₂ (·*·) (congrArg (fun x => p (t x)) hl) (congrArg (fun x => p (t x)) hr))
  exact (SourceUnitaryWeightSplitCoordinatesR8.AlgebraPart.points_diagram F L d n lam hn hLang K hquad e w hw hDescent
    (S ⊗[L] S) (comulAlgHom L S)).trans
      (hc.trans ((congrArg₂ (·*·) hleft.symm hright.symm).trans hsource.symm))

def equiv : L ⊗[F] R ≃ₐc[L] S :=
  ScalarExtensionBialgebraMapR7.equiv F L R S E
    (counit_square F L d n lam hn hLang K hquad e w hw hDescent)
    (comul_square F L d n lam hn hLang K hquad e w hw hDescent)

theorem equiv_toAlgEquiv :
    (equiv F L d n lam hn hLang K hquad e w hw hDescent).toAlgEquiv=E := rfl

end Feit.SourceUnitaryWeightSplitCoordinatesR8.HopfPart
