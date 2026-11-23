import Feit.MatrixSubalgebraSpecialHopfR7
import Feit.SpecialLinearCentralizerHopfR6
import Feit.SpecialLinearWeightProperR6

/-! The actual matrix-subalgebra SL coordinates are a quotient of ambient SL
coordinates. The map comes from the literal universal matrix; entry formulas,
surjectivity and Hopf compatibility are proved, not assumed. -/
noncomputable section
open scoped Classical BigOperators TensorProduct
open Bialgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.MatrixSubalgebraSpecialAmbientCoordinateR7
open MatrixSubalgebraSpecialCoordinateR7 MatrixSubalgebraSpecialHopfR7
open MatrixSubalgebraUnitCoordinateR7 MatrixSubalgebraSpecialFunctorR7
open SpecialLinearWeightProperR6

universe u
variable (F I : Type u) [Field F] [Fintype I] [DecidableEq I]
  (B : Subalgebra F (Matrix I I F))
local instance specialCommRing : CommRing (SpecialRing F I B) := inferInstance
local instance specialAlgebra : Algebra F (SpecialRing F I B) := inferInstance

local notation "AmbientRing" => SpecialLinearCentralizerCoordinateR6.SpecialRing F I (fun _ => 0)

def ambientPullback : AmbientRing →ₐ[F] SpecialRing F I B :=
  SpecialLinearCentralizerCoordinateR6.fromSpecial F I (fun _ => 0)
    ((zeroEquiv I (SpecialRing F I B)).symm (toSpecial F I B (AlgHom.id F _)).val)

theorem ambientPullback_entry (i j : I) :
    ambientPullback F I B (SpecialLinearCentralizerCoordinateR6.specialQuotient F I (fun _ => 0)
      (GeneralLinearCentralizerCoordinateR6.quotientMap F I (fun _ => 0)
        (GeneralLinearCoordinateAlgebraR6.entry F I i j)))=
      specialQuotient F I B (quotientMap F I B (GeneralLinearCoordinateAlgebraR6.entry F I i j)) := by
  rw [ambientPullback,SpecialLinearCentralizerCoordinateR6.fromSpecial_entry]
  change (toSpecial F I B (AlgHom.id F _)).val.val i j=_
  rw [toSpecial_entry]
  rfl

theorem ambientPullback_comp :
    (ambientPullback F I B).comp
      ((SpecialLinearCentralizerCoordinateR6.specialQuotient F I (fun _ => 0)).comp
        (GeneralLinearCentralizerCoordinateR6.quotientMap F I (fun _ => 0)))=
      (specialQuotient F I B).comp (quotientMap F I B) := by
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext F I (A := SpecialRing F I B)
  intro i j
  exact ambientPullback_entry F I B i j

theorem ambientPullback_surjective : Function.Surjective (ambientPullback F I B) := by
  intro x
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨SpecialLinearCentralizerCoordinateR6.specialQuotient F I (fun _ => 0)
    (GeneralLinearCentralizerCoordinateR6.quotientMap F I (fun _ => 0) z),?_⟩
  have ht := AlgHom.congr_fun (ambientPullback_comp F I B) z
  change ambientPullback F I B (SpecialLinearCentralizerCoordinateR6.specialQuotient F I (fun _ => 0)
    (GeneralLinearCentralizerCoordinateR6.quotientMap F I (fun _ => 0) z))=
      specialQuotient F I B (quotientMap F I B z) at ht
  rw [ht]
  exact (congrArg (specialQuotient F I B) hz).trans hy

theorem toSpecial_ambientPullback {A : Type u} [CommRing A] [Algebra F A]
    (f : SpecialRing F I B →ₐ[F] A) :
    SpecialLinearCentralizerCoordinateR6.toSpecial F I (fun _ => 0) (f.comp (ambientPullback F I B))=
      (zeroEquiv I A).symm (toSpecial F I B f).val := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  rw [SpecialLinearCentralizerCoordinateR6.toSpecial_entry,AlgHom.comp_apply,ambientPullback_entry]
  exact (toSpecial_entry F I B f i j).symm

theorem ambientPullback_counit :
    (counitAlgHom F (SpecialRing F I B)).comp (ambientPullback F I B)=
      counitAlgHom F AmbientRing := by
  apply Ideal.Quotient.algHom_ext
  apply Ideal.Quotient.algHom_ext
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext F I
  intro i j
  change counitAlgHom F (SpecialRing F I B)
      (ambientPullback F I B (SpecialLinearCentralizerCoordinateR6.specialQuotient F I (fun _ => 0)
        (GeneralLinearCentralizerCoordinateR6.quotientMap F I (fun _ => 0)
          (GeneralLinearCoordinateAlgebraR6.entry F I i j))))=
    counitAlgHom F AmbientRing
      (SpecialLinearCentralizerCoordinateR6.specialQuotient F I (fun _ => 0)
        (GeneralLinearCentralizerCoordinateR6.quotientMap F I (fun _ => 0)
          (GeneralLinearCoordinateAlgebraR6.entry F I i j)))
  rw [ambientPullback_entry,MatrixSubalgebraSpecialHopfR7.counit_eq,
    SpecialLinearCentralizerHopfR6.counit_eq,fromSpecial_entry,
    SpecialLinearCentralizerCoordinateR6.fromSpecial_entry]
  rfl

theorem ambientPullback_comul :
    (Algebra.TensorProduct.map (ambientPullback F I B) (ambientPullback F I B)).comp
      (comulAlgHom F AmbientRing)=
        (comulAlgHom F (SpecialRing F I B)).comp (ambientPullback F I B) := by
  apply Ideal.Quotient.algHom_ext
  apply Ideal.Quotient.algHom_ext
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext F I
    (A := SpecialRing F I B ⊗[F] SpecialRing F I B)
  intro i j
  change (Algebra.TensorProduct.map (ambientPullback F I B) (ambientPullback F I B))
      (comulAlgHom F AmbientRing
        (SpecialLinearCentralizerCoordinateR6.specialQuotient F I (fun _ => 0)
          (GeneralLinearCentralizerCoordinateR6.quotientMap F I (fun _ => 0)
            (GeneralLinearCoordinateAlgebraR6.entry F I i j))))=
    comulAlgHom F (SpecialRing F I B)
      (ambientPullback F I B (SpecialLinearCentralizerCoordinateR6.specialQuotient F I (fun _ => 0)
        (GeneralLinearCentralizerCoordinateR6.quotientMap F I (fun _ => 0)
          (GeneralLinearCoordinateAlgebraR6.entry F I i j))))
  rw [ambientPullback_entry,SpecialLinearCentralizerHopfR6.comul_entry,
    MatrixSubalgebraSpecialHopfR7.comul_entry]
  simp only [map_sum,Algebra.TensorProduct.map_tmul,ambientPullback_entry]

def ambientBialgHom : AmbientRing →ₐc[F] SpecialRing F I B :=
  .ofAlgHom (ambientPullback F I B) (ambientPullback_counit F I B) (ambientPullback_comul F I B)

end Feit.MatrixSubalgebraSpecialAmbientCoordinateR7
