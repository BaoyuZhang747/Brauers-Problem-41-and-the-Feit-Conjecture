import Feit.QuadraticSpecialUnitarySplitBaseChangeR7
import Feit.QuadraticUnitarySubalgebraSpecialHopfR7
import Feit.SpecialLinearCentralizerHopfR6
import Feit.ScalarExtensionBialgebraMapR7

/-! The actual ambient quadratic SU splitting preserves the genuine
scalar-extended Hopf law. The counit and multiplication squares follow from
the proved multiplicative point equivalence, with no compatibility premise. -/

noncomputable section
open scoped Classical TensorProduct
open Bialgebra
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticSpecialUnitarySplitHopfR7
open Matrix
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

variable (I J F K : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field F] [Finite F] [Field K] [Algebra F K] (hquad : Module.finrank F K=2)
  (L : Type) [Field L] [Algebra F L] (e : K →ₐ[F] L) (v : J ≃ I)
  (h : GeneralLinearGroup I L)
local notation "B₀" => (⊤ : Subalgebra K (Matrix I I K))
local notation "R" => QuadraticSpecialUnitarySplitPointsR7.RationalRing I F K hquad
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J (fun _=>0)
local notation "E" => QuadraticSpecialUnitarySplitBaseChangeR7.equiv I J F K hquad L e v h

@[reducible] local instance sourceCommRing : CommRing R :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing I F K hquad B₀))
@[reducible] local instance sourceHopf : HopfAlgebra F R :=
  QuadraticUnitarySubalgebraSpecialHopfR7.coordinateHopf I F K hquad B₀
@[reducible] local instance targetCommRing : CommRing S :=
  inferInstanceAs (CommRing (SpecialLinearCentralizerCoordinateR6.SpecialRing L J (fun _=>0)))
@[reducible] local instance targetHopf : HopfAlgebra L S :=
  SpecialLinearCentralizerHopfR6.coordinateHopf L J (fun _=>0)
@[reducible] local instance tensorHopf : HopfAlgebra L (L ⊗[F] R) := inferInstance
local instance targetTower : IsScalarTower F L S := inferInstance

theorem counit_square : restriction F L R L ((counitAlgHom L S).comp (E).toAlgHom)=
    (Algebra.ofId F L).comp (counitAlgHom F R) := by
  apply (QuadraticUnitarySubalgebraSpecialCoordinateR7.coordinateEquiv I F K hquad B₀).injective
  apply (QuadraticSpecialUnitarySplitPointsR7.pointEquiv I J F K hquad L e v h L).injective
  change QuadraticSpecialUnitarySplitPointsR7.pointEquiv I J F K hquad L e v h L
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad B₀
      (QuadraticSpecialUnitarySplitPointsR7.restrict I F K hquad L L
        ((counitAlgHom L S).comp (E).toAlgHom)))=
    QuadraticSpecialUnitarySplitPointsR7.pointEquiv I J F K hquad L e v h L
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad B₀
        ((Algebra.ofId F L).comp (counitAlgHom F R)))
  rw [QuadraticSpecialUnitarySplitBaseChangeR7.points_diagram I J F K hquad L e v h L,
    QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial_comp I F K hquad B₀ (A := F) (B := L),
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
  apply (QuadraticUnitarySubalgebraSpecialCoordinateR7.coordinateEquiv I F K hquad B₀).injective
  apply (QuadraticSpecialUnitarySplitPointsR7.pointEquiv I J F K hquad L e v h (S ⊗[L] S)).injective
  change QuadraticSpecialUnitarySplitPointsR7.pointEquiv I J F K hquad L e v h (S ⊗[L] S)
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad B₀
      (QuadraticSpecialUnitarySplitPointsR7.restrict I F K hquad L (S ⊗[L] S)
        ((comulAlgHom L S).comp (E).toAlgHom)))=
    QuadraticSpecialUnitarySplitPointsR7.pointEquiv I J F K hquad L e v h (S ⊗[L] S)
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad B₀
        ((pair F L R S f0).comp (comulAlgHom F R)))
  let p := QuadraticSpecialUnitarySplitPointsR7.pointEquiv I J F K hquad L e v h (S ⊗[L] S)
  let t := QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad B₀ (A := S ⊗[L] S)
  let q := SpecialLinearCentralizerCoordinateR6.toSpecial L J (fun _=>0) (A := S ⊗[L] S)
  have hc : q (comulAlgHom L S)=q Algebra.TensorProduct.includeLeft * q Algebra.TensorProduct.includeRight := by
    exact (congrArg q (SpecialLinearCentralizerHopfR6.comul_eq L J (fun _=>0))).trans
      (SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial L J (fun _=>0) _)
  have hleft := QuadraticSpecialUnitarySplitBaseChangeR7.points_diagram I J F K hquad L e v h
    (S ⊗[L] S) (Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S)
  have hright := QuadraticSpecialUnitarySplitBaseChangeR7.points_diagram I J F K hquad L e v h
    (S ⊗[L] S) (Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S)
  have hsource : p (t ((pair F L R S f0).comp (comulAlgHom F R)))=
      p (t (restriction F L R (S ⊗[L] S) ((Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom))) *
      p (t (restriction F L R (S ⊗[L] S) ((Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom))) := by
    exact ((congrArg p (source_comul_points I F K hquad B₀ (pair F L R S f0))).trans
      (map_mul p _ _)).trans
        (congrArg₂ (·*·) (congrArg (fun x => p (t x)) hl) (congrArg (fun x => p (t x)) hr))
  exact (QuadraticSpecialUnitarySplitBaseChangeR7.points_diagram I J F K hquad L e v h
    (S ⊗[L] S) (comulAlgHom L S)).trans
      (hc.trans ((congrArg₂ (·*·) hleft.symm hright.symm).trans hsource.symm))

def equiv : L ⊗[F] R ≃ₐc[L] S :=
  ScalarExtensionBialgebraMapR7.equiv F L R S E
    (counit_square I J F K hquad L e v h)
    (comul_square I J F K hquad L e v h)

theorem equiv_toAlgEquiv :
    (equiv I J F K hquad L e v h).toAlgEquiv=E := rfl

end Feit.QuadraticSpecialUnitarySplitHopfR7
