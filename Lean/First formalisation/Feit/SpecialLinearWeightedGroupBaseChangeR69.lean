import Feit.SpecialLinearWeightedBaseChangeR69
import Feit.SpecialLinearSplitHopfR7
import Feit.ScalarExtensionHopfPullbackR7
import Feit.SpecialLinearCentralizerSchemeR6

/-! The SAME weighted tensor coordinate comparison respects counit and
comultiplication, hence the existing categorical pullback group structure.
No Hopf compatibility, group isomorphism, or finite-model Domain is a premise.
The finite-type, Frobenius and original positive-word attachments are separate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
open Bialgebra
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearWeightedGroupBaseChangeR69
open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerHopfR6
open ScalarExtensionBialgebraMapR7
section ClosedComul
variable (K J : Type) [CommRing K] [Fintype J] [DecidableEq J] (v : J → ℤ)
local notation "R0" => SpecialRing K J v
@[reducible] local instance closedCommRing : CommRing R0 :=
  inferInstanceAs (CommRing (SpecialRing K J v))
@[reducible] local instance closedHopf : HopfAlgebra K R0 := coordinateHopf K J v

private theorem toSpecial_comul_closed :
    toSpecial K J v (comulAlgHom K R0) =
      toSpecial K J v (Algebra.TensorProduct.includeLeft : R0 →ₐ[K] R0 ⊗[K] R0) *
        toSpecial K J v (Algebra.TensorProduct.includeRight : R0 →ₐ[K] R0 ⊗[K] R0) :=
  (congrArg (toSpecial K J v (A := R0 ⊗[K] R0)) (comul_eq K J v)).trans
    (toSpecial_fromSpecial K J v _)

private theorem toSpecial_comul_comp_closed (A : Type) [CommRing A] [Algebra K A]
    (p : R0 ⊗[K] R0 →ₐ[K] A) :
    toSpecial K J v (p.comp (comulAlgHom K R0)) =
      toSpecial K J v (p.comp (Algebra.TensorProduct.includeLeft : R0 →ₐ[K] R0 ⊗[K] R0)) *
        toSpecial K J v (p.comp (Algebra.TensorProduct.includeRight : R0 →ₐ[K] R0 ⊗[K] R0)) := by
  let r := toSpecial K J v (A := R0 ⊗[K] R0)
  let mu := SpecialLinearWeightBlocksR6.specialMap J v p.toRingHom
  exact (toSpecial_comp K J v (comulAlgHom K R0) p).trans
    ((congrArg mu (toSpecial_comul_closed K J v)).trans
      ((map_mul mu (r Algebra.TensorProduct.includeLeft)
        (r Algebra.TensorProduct.includeRight)).trans
        (congrArg₂ (·*·)
          (toSpecial_comp K J v
            (Algebra.TensorProduct.includeLeft : R0 →ₐ[K] R0 ⊗[K] R0) p).symm
          (toSpecial_comp K J v
            (Algebra.TensorProduct.includeRight : R0 →ₐ[K] R0 ⊗[K] R0) p).symm)))
end ClosedComul

variable (I F L : Type) [Fintype I] [DecidableEq I]
  [CommRing F] [CommRing L] [Algebra F L] (w : I → ℤ)
local notation "R" => SpecialRing F I w
local notation "S" => SpecialRing L I w
local notation "E" => SpecialLinearWeightedBaseChangeR69.equiv I F L w

@[reducible] local instance sourceCommRing : CommRing R := inferInstanceAs (CommRing (SpecialRing F I w))
@[reducible] local instance sourceHopf : HopfAlgebra F R := coordinateHopf F I w
@[reducible] local instance targetCommRing : CommRing S := inferInstanceAs (CommRing (SpecialRing L I w))
@[reducible] local instance targetHopf : HopfAlgebra L S := coordinateHopf L I w
@[reducible] local instance tensorHopf : HopfAlgebra L (L ⊗[F] R) := inferInstance
local instance targetTower : IsScalarTower F L S := inferInstance

theorem counit_square : restriction F L R L ((counitAlgHom L S).comp (E).toAlgHom) =
    (Algebra.ofId F L).comp (counitAlgHom F R) := by
  apply (coordinateEquiv F I w).injective
  change toSpecial F I w (SpecialLinearWeightedBaseChangeR69.restrict I F L w L
      ((counitAlgHom L S).comp (E).toAlgHom)) =
    toSpecial F I w ((Algebra.ofId F L).comp (counitAlgHom F R))
  simp only [SpecialLinearWeightedBaseChangeR69.points_diagram I F L w L,
    toSpecial_comp F I w (A := F) (B := L), counit_eq,
    toSpecial_fromSpecial, map_one]

theorem comul_square : restriction F L R (S ⊗[L] S) ((comulAlgHom L S).comp (E).toAlgHom) =
    (pair F L R S (restriction F L R S (E).toAlgHom)).comp (comulAlgHom F R) := by
  let f0 := restriction F L R S (E).toAlgHom
  have hl : (pair F L R S f0).comp
      (Algebra.TensorProduct.includeLeft : R →ₐ[F] R ⊗[F] R) =
      restriction F L R (S ⊗[L] S)
        ((Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom) := by
    ext x
    change pair F L R S f0 (x ⊗ₜ[F] 1) = (E) (1 ⊗ₜ[F] x) ⊗ₜ[L] 1
    rw [pair_tmul]
    simp only [map_one]
    rfl
  have hr : (pair F L R S f0).comp
      (Algebra.TensorProduct.includeRight : R →ₐ[F] R ⊗[F] R) =
      restriction F L R (S ⊗[L] S)
        ((Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom) := by
    ext x
    change pair F L R S f0 (1 ⊗ₜ[F] x) = 1 ⊗ₜ[L] (E) (1 ⊗ₜ[F] x)
    rw [pair_tmul]
    simp only [map_one]
    rfl
  apply (coordinateEquiv F I w).injective
  change toSpecial F I w (SpecialLinearWeightedBaseChangeR69.restrict I F L w (S ⊗[L] S)
      ((comulAlgHom L S).comp (E).toAlgHom)) =
    toSpecial F I w ((pair F L R S f0).comp (comulAlgHom F R))
  let t := toSpecial F I w (A := S ⊗[L] S)
  let q := toSpecial L I w (A := S ⊗[L] S)
  have hc : q (comulAlgHom L S) = q Algebra.TensorProduct.includeLeft * q Algebra.TensorProduct.includeRight :=
    toSpecial_comul_closed L I w
  have hleft := SpecialLinearWeightedBaseChangeR69.points_diagram I F L w
    (S ⊗[L] S) (Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S)
  have hright := SpecialLinearWeightedBaseChangeR69.points_diagram I F L w
    (S ⊗[L] S) (Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S)
  have hsource : t ((pair F L R S f0).comp (comulAlgHom F R)) =
      t ((pair F L R S f0).comp Algebra.TensorProduct.includeLeft) *
      t ((pair F L R S f0).comp Algebra.TensorProduct.includeRight) :=
    toSpecial_comul_comp_closed F I w (S ⊗[L] S) (pair F L R S f0)
  have hsource := hsource.trans
    (congrArg₂ (·*·) (congrArg t hl) (congrArg t hr))
  exact (SpecialLinearWeightedBaseChangeR69.points_diagram I F L w
    (S ⊗[L] S) (comulAlgHom L S)).trans
      (hc.trans ((congrArg₂ (·*·) hleft.symm hright.symm).trans hsource.symm))

def equiv : L ⊗[F] R ≃ₐc[L] S :=
  ScalarExtensionBialgebraMapR7.equiv F L R S E
    (counit_square I F L w) (comul_square I F L w)

theorem equiv_toAlgEquiv : (equiv I F L w).toAlgEquiv = E := rfl

def pullbackGroup : Grp (Over (Spec (CommRingCat.of L))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp.obj
    (SpecialLinearCentralizerSchemeR6.specialGroup F I w)

def groupIso : pullbackGroup I F L w ≅ SpecialLinearCentralizerSchemeR6.specialGroup L I w :=
  ScalarExtensionHopfPullbackR7.groupIso F L R ≪≫
    ScalarExtensionHopfSpecR7.groupIso F L R S (equiv I F L w)

theorem groupIso_underlying : (groupIso I F L w).hom.hom.hom.left =
    (pullbackSymmetry ..).hom ≫ (pullbackSpecIso F L R).hom ≫
      Spec.map (CommRingCat.ofHom (E).symm.toRingHom) := by
  change ((_ ≫ _) ≫ _) = (_ ≫ (_ ≫ _))
  rw [Category.assoc]
  rfl

theorem groupIso_projection : (groupIso I F L w).hom.hom.hom.left ≫
    (SpecialLinearCentralizerSchemeR6.specialGroup L I w).X.hom =
      pullback.snd (SpecialLinearCentralizerSchemeR6.specialGroup F I w).X.hom
        (Spec.map (CommRingCat.ofHom (algebraMap F L))) :=
  (groupIso I F L w).hom.hom.hom.w

end Feit.SpecialLinearWeightedGroupBaseChangeR69
