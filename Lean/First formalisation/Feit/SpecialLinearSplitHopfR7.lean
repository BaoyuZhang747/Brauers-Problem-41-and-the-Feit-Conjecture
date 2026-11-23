import Feit.SpecialLinearSplitBaseChangeR7
import Feit.SpecialLinearCentralizerHopfR6
import Feit.ScalarExtensionBialgebraMapR7

/-! The actual ambient SL splitting preserves the genuine
scalar-extended Hopf law. The counit and multiplication squares follow from
the proved multiplicative point equivalence, with no compatibility premise. -/

noncomputable section
open scoped Classical TensorProduct
open Bialgebra
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearSplitHopfR7
open Matrix
open ScalarExtensionBialgebraMapR7

section Generic
variable (F I : Type) [CommRing F] [Fintype I] [DecidableEq I] (w : I → ℤ)
local notation "R₁" => SpecialLinearCentralizerCoordinateR6.SpecialRing F I w
local instance genericCommRing : CommRing R₁ :=
  inferInstanceAs (CommRing (GeneralLinearCentralizerCoordinateR6.CentralizerRing F I w ⧸
    SpecialLinearCentralizerCoordinateR6.determinantIdeal F I w))
local instance genericTensorCommRing : CommRing (R₁ ⊗[F] R₁) :=
  Algebra.TensorProduct.instCommRing (R := F) (A := R₁) (B := R₁)

private theorem source_map_points
    {A C : Type} [CommRing A] [Algebra F A] [CommRing C] [Algebra F C]
    (f : A →ₐ[F] C) (p : R₁ →ₐ[F] A) (q : R₁ →ₐ[F] C) (hp : f.comp p=q) :
    SpecialLinearWeightBlocksR6.specialMap I w f.toRingHom
      (SpecialLinearCentralizerCoordinateR6.toSpecial F I w p)=
      SpecialLinearCentralizerCoordinateR6.toSpecial F I w q :=
  (SpecialLinearCentralizerCoordinateR6.toSpecial_comp F I w
    (A := A) (B := C) p f).symm.trans
      (congrArg (SpecialLinearCentralizerCoordinateR6.toSpecial F I w (A := C)) hp)

private theorem source_comul_points
    {A : Type} [CommRing A] [Algebra F A] (f : R₁ ⊗[F] R₁ →ₐ[F] A) :
    SpecialLinearCentralizerCoordinateR6.toSpecial F I w (f.comp (comulAlgHom F R₁))=
      SpecialLinearCentralizerCoordinateR6.toSpecial F I w (f.comp Algebra.TensorProduct.includeLeft) *
      SpecialLinearCentralizerCoordinateR6.toSpecial F I w (f.comp Algebra.TensorProduct.includeRight) := by
  let t := SpecialLinearCentralizerCoordinateR6.toSpecial F I w (A := R₁ ⊗[F] R₁)
  let m := SpecialLinearWeightBlocksR6.specialMap I w f.toRingHom
  have hc : t (comulAlgHom F R₁)=t Algebra.TensorProduct.includeLeft*t Algebra.TensorProduct.includeRight :=
    (congrArg t (SpecialLinearCentralizerHopfR6.comul_eq F I w)).trans
      (SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial F I w _)
  have hl := source_map_points F I w f
    (Algebra.TensorProduct.includeLeft : R₁ →ₐ[F] R₁ ⊗[F] R₁)
    (f.comp Algebra.TensorProduct.includeLeft) rfl
  have hr := source_map_points F I w f
    (Algebra.TensorProduct.includeRight : R₁ →ₐ[F] R₁ ⊗[F] R₁)
    (f.comp Algebra.TensorProduct.includeRight) rfl
  exact (SpecialLinearCentralizerCoordinateR6.toSpecial_comp F I w
    (A := R₁ ⊗[F] R₁) (B := A) (comulAlgHom F R₁) f).trans
      ((congrArg m hc).trans ((map_mul m _ _).trans (congrArg₂ (·*·) hl hr)))
end Generic

variable (I J F L : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing F] [CommRing L] [Algebra F L] (v : J ≃ I) (h : GeneralLinearGroup I L)
local notation "R" => SpecialLinearSplitPointsR7.RationalRing I F
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J (fun _=>0)
local notation "E" => SpecialLinearSplitBaseChangeR7.equiv I J F L v h

@[reducible] local instance sourceCommRing : CommRing R :=
  inferInstanceAs (CommRing (SpecialLinearCentralizerCoordinateR6.SpecialRing F I (fun _=>0)))
@[reducible] local instance sourceHopf : HopfAlgebra F R :=
  SpecialLinearCentralizerHopfR6.coordinateHopf F I (fun _=>0)
@[reducible] local instance targetCommRing : CommRing S :=
  inferInstanceAs (CommRing (SpecialLinearCentralizerCoordinateR6.SpecialRing L J (fun _=>0)))
@[reducible] local instance targetHopf : HopfAlgebra L S :=
  SpecialLinearCentralizerHopfR6.coordinateHopf L J (fun _=>0)
@[reducible] local instance tensorHopf : HopfAlgebra L (L ⊗[F] R) := inferInstance
local instance targetTower : IsScalarTower F L S := inferInstance

theorem counit_square : restriction F L R L ((counitAlgHom L S).comp (E).toAlgHom)=
    (Algebra.ofId F L).comp (counitAlgHom F R) := by
  apply (SpecialLinearCentralizerCoordinateR6.coordinateEquiv F I (fun _=>0)).injective
  apply (SpecialLinearSplitPointsR7.pointEquiv I J L v h L).injective
  change SpecialLinearSplitPointsR7.pointEquiv I J L v h L
    (SpecialLinearCentralizerCoordinateR6.toSpecial F I (fun _=>0)
      (SpecialLinearSplitPointsR7.restrict I F L L
        ((counitAlgHom L S).comp (E).toAlgHom)))=
    SpecialLinearSplitPointsR7.pointEquiv I J L v h L
      (SpecialLinearCentralizerCoordinateR6.toSpecial F I (fun _=>0)
        ((Algebra.ofId F L).comp (counitAlgHom F R)))
  simp only [SpecialLinearSplitBaseChangeR7.points_diagram I J F L v h L,
    SpecialLinearCentralizerCoordinateR6.toSpecial_comp F I (fun _=>0) (A := F) (B := L),
    SpecialLinearCentralizerHopfR6.counit_eq,
    SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial,map_one]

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
  apply (SpecialLinearCentralizerCoordinateR6.coordinateEquiv F I (fun _=>0)).injective
  apply (SpecialLinearSplitPointsR7.pointEquiv I J L v h (S ⊗[L] S)).injective
  change SpecialLinearSplitPointsR7.pointEquiv I J L v h (S ⊗[L] S)
    (SpecialLinearCentralizerCoordinateR6.toSpecial F I (fun _=>0)
      (SpecialLinearSplitPointsR7.restrict I F L (S ⊗[L] S)
        ((comulAlgHom L S).comp (E).toAlgHom)))=
    SpecialLinearSplitPointsR7.pointEquiv I J L v h (S ⊗[L] S)
      (SpecialLinearCentralizerCoordinateR6.toSpecial F I (fun _=>0)
        ((pair F L R S f0).comp (comulAlgHom F R)))
  let p := SpecialLinearSplitPointsR7.pointEquiv I J L v h (S ⊗[L] S)
  let t := SpecialLinearCentralizerCoordinateR6.toSpecial F I (fun _=>0) (A := S ⊗[L] S)
  let q := SpecialLinearCentralizerCoordinateR6.toSpecial L J (fun _=>0) (A := S ⊗[L] S)
  have hc : q (comulAlgHom L S)=q Algebra.TensorProduct.includeLeft * q Algebra.TensorProduct.includeRight := by
    exact (congrArg q (SpecialLinearCentralizerHopfR6.comul_eq L J (fun _=>0))).trans
      (SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial L J (fun _=>0) _)
  have hleft := SpecialLinearSplitBaseChangeR7.points_diagram I J F L v h
    (S ⊗[L] S) (Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S)
  have hright := SpecialLinearSplitBaseChangeR7.points_diagram I J F L v h
    (S ⊗[L] S) (Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S)
  have hsource : p (t ((pair F L R S f0).comp (comulAlgHom F R)))=
      p (t (restriction F L R (S ⊗[L] S) ((Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom))) *
      p (t (restriction F L R (S ⊗[L] S) ((Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom))) := by
    exact ((congrArg p (source_comul_points F I (fun _=>0) (pair F L R S f0))).trans
      (map_mul p _ _)).trans
        (congrArg₂ (·*·) (congrArg (fun x => p (t x)) hl) (congrArg (fun x => p (t x)) hr))
  exact (SpecialLinearSplitBaseChangeR7.points_diagram I J F L v h
    (S ⊗[L] S) (comulAlgHom L S)).trans
      (hc.trans ((congrArg₂ (·*·) hleft.symm hright.symm).trans hsource.symm))

def equiv : L ⊗[F] R ≃ₐc[L] S :=
  ScalarExtensionBialgebraMapR7.equiv F L R S E
    (counit_square I J F L v h)
    (comul_square I J F L v h)

theorem equiv_toAlgEquiv :
    (equiv I J F L v h).toAlgEquiv=E := rfl

end Feit.SpecialLinearSplitHopfR7
