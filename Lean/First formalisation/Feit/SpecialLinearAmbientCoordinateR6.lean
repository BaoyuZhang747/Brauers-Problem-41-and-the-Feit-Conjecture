import Feit.SpecialLinearCentralizerHopfR6
import Feit.SpecialLinearWeightProperR6

/-! The actual coordinate quotient from ambient SL (zero weights) onto the
SL centralizer coordinates. Its literal matrix-entry pullback is surjective
and preserves the Hopf operations. -/

noncomputable section
open scoped Classical BigOperators TensorProduct
open Bialgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearAmbientCoordinateR6
open SpecialLinearCentralizerCoordinateR6 SpecialLinearWeightBlocksR6
open SpecialLinearCentralizerHopfR6 SpecialLinearWeightProperR6
open GeneralLinearCentralizerCoordinateR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

local instance specialCommRing : CommRing (SpecialRing K I w) := inferInstance
local instance specialAlgebra : Algebra K (SpecialRing K I w) := inferInstance

def ambientPullback : SpecialRing K I (fun _ => 0) →ₐ[K] SpecialRing K I w :=
  fromSpecial K I (fun _ => 0)
    (forgetWeights I w (SpecialRing K I w) (toSpecial K I w (AlgHom.id K _)))

theorem ambientPullback_entry (i j : I) :
    ambientPullback K I w (specialQuotient K I (fun _ => 0)
      (quotientMap K I (fun _ => 0) (GeneralLinearCoordinateAlgebraR6.entry K I i j)))=
        specialQuotient K I w (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j)) := by
  rw [ambientPullback,fromSpecial_entry]
  change (toSpecial K I w (AlgHom.id K _)).val.val i j=_
  rw [toSpecial_entry]
  rfl

theorem ambientPullback_comp :
    (ambientPullback K I w).comp ((specialQuotient K I (fun _ => 0)).comp
      (quotientMap K I (fun _ => 0)))=
        (specialQuotient K I w).comp (quotientMap K I w) := by
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext K I (A := SpecialRing K I w)
  intro i j
  exact ambientPullback_entry K I w i j

theorem ambientPullback_surjective : Function.Surjective (ambientPullback K I w) := by
  intro x
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨specialQuotient K I (fun _ => 0) (quotientMap K I (fun _ => 0) z),?_⟩
  have h := AlgHom.congr_fun (ambientPullback_comp K I w) z
  change ambientPullback K I w (specialQuotient K I (fun _ => 0)
    (quotientMap K I (fun _ => 0) z))=specialQuotient K I w (quotientMap K I w z) at h
  rw [h]
  exact (congrArg (specialQuotient K I w) hz).trans hy

theorem toSpecial_ambientPullback {A : Type u} [CommRing A] [Algebra K A]
    (f : SpecialRing K I w →ₐ[K] A) :
    toSpecial K I (fun _ => 0) (f.comp (ambientPullback K I w))=
      forgetWeights I w A (toSpecial K I w f) := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  rw [toSpecial_entry,AlgHom.comp_apply,ambientPullback_entry]
  exact (toSpecial_entry K I w f i j).symm

theorem ambientPullback_counit :
    (counitAlgHom K (SpecialRing K I w)).comp (ambientPullback K I w)=
      counitAlgHom K (SpecialRing K I (fun _ => 0)) := by
  apply Ideal.Quotient.algHom_ext
  apply Ideal.Quotient.algHom_ext
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext K I
  intro i j
  change counitAlgHom K (SpecialRing K I w)
      (ambientPullback K I w (specialQuotient K I (fun _ => 0)
        (quotientMap K I (fun _ => 0) (GeneralLinearCoordinateAlgebraR6.entry K I i j))))=
    counitAlgHom K (SpecialRing K I (fun _ => 0))
      (specialQuotient K I (fun _ => 0) (quotientMap K I (fun _ => 0)
        (GeneralLinearCoordinateAlgebraR6.entry K I i j)))
  rw [ambientPullback_entry,SpecialLinearCentralizerHopfR6.counit_eq,
    SpecialLinearCentralizerHopfR6.counit_eq,fromSpecial_entry,fromSpecial_entry]
  rfl

theorem ambientPullback_comul :
    (Algebra.TensorProduct.map (ambientPullback K I w) (ambientPullback K I w)).comp
      (comulAlgHom K (SpecialRing K I (fun _ => 0)))=
        (comulAlgHom K (SpecialRing K I w)).comp (ambientPullback K I w) := by
  apply Ideal.Quotient.algHom_ext
  apply Ideal.Quotient.algHom_ext
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext K I
    (A := SpecialRing K I w ⊗[K] SpecialRing K I w)
  intro i j
  change (Algebra.TensorProduct.map (ambientPullback K I w) (ambientPullback K I w))
      (comulAlgHom K (SpecialRing K I (fun _ => 0))
        (specialQuotient K I (fun _ => 0) (quotientMap K I (fun _ => 0)
          (GeneralLinearCoordinateAlgebraR6.entry K I i j))))=
    comulAlgHom K (SpecialRing K I w)
      (ambientPullback K I w (specialQuotient K I (fun _ => 0)
        (quotientMap K I (fun _ => 0) (GeneralLinearCoordinateAlgebraR6.entry K I i j))))
  rw [ambientPullback_entry,SpecialLinearCentralizerHopfR6.comul_entry,
    SpecialLinearCentralizerHopfR6.comul_entry]
  simp only [map_sum,Algebra.TensorProduct.map_tmul,ambientPullback_entry]

def ambientBialgHom : SpecialRing K I (fun _ => 0) →ₐc[K] SpecialRing K I w :=
  .ofAlgHom (ambientPullback K I w) (ambientPullback_counit K I w) (ambientPullback_comul K I w)

end Feit.SpecialLinearAmbientCoordinateR6
