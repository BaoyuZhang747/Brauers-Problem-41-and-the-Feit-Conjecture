import Feit.E7OrderSixOriginalFamilyInputsR48
import Feit.E7OrderSixMovedScalarR48
import Feit.E7IsolatedJordanTransportR36

/-! The SAME order-six Jordan source and full-centralizer unipotent family.
The raw shifted uniform formula, injective unipotent pullback, canonical
covariance and torus-function transport determine the moving labels. The
unitary shift is retained, and both the opposition and positive-field Weyl
reindexings must commute with it. No selected-label or projection-fixity
outcome is a source field. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.E7OrderSixOriginalUniformSourceR50
open E7OrderSixOriginalFamilyInputsR48 E7OrderSixOriginalLabelsR48
open E7OrderSixMovedScalarR48

variable {N : Type} [Group N] [Fintype N]

/-- Primitive uniform and covariance dictionary on the SAME J. The cover
need not surject on finite points; only its unipotent restriction is injective. -/
structure Source (P : FamilySource N FactorFixedLabel component) where
  coverType : Type
  cover : coverType → P.jdU
  [weylFintype : Fintype P.jdW]
  restriction_injective : Function.Injective
    (fun i : FactorFixedLabel => fun x => P.jdJ.unipotent i (cover x))
  weylCharacter : FactorFixedLabel → Irr P.jdW
  torusFunction : P.jdW → coverType → ℂ
  scale : FactorFixedLabel → ℂ
  shift : P.jdW
  uniform_formula : ∀ i x, P.jdJ.unipotent i (cover x)=
    scale i * ∑ w : P.jdW, weylCharacter i (w*shift)*torusFunction w x
  opposition : ℕ → coverType → coverType
  oppositionWeyl : ℕ → P.jdW
  opposition_shift : ∀ m, Commute (oppositionWeyl m) shift
  opposition_covariance : ∀ m, (2*m+1).Coprime 12 → ∀ i x,
    P.jdJ.unipotent
      (P.jdJ.conjugationLabel ((P.jdIota P.jdT*P.jdY)^(2*m+1))
        (selectedOpposition P.jdU0 (2*m+1)) i) (cover x)=
      P.jdJ.unipotent i (cover (opposition m x))
  opposition_torus : ∀ m, (2*m+1).Coprime 12 → ∀ w x,
    torusFunction w (opposition m x)=
      torusFunction (oppositionWeyl m*w*(oppositionWeyl m)⁻¹) x
  field : coverType → coverType
  fieldWeyl : P.jdW
  field_shift : Commute fieldWeyl shift
  field_covariance : ∀ i x,
    P.jdJ.unipotent (P.jdFieldLabel i) (cover x)=P.jdJ.unipotent i (cover (field x))
  field_torus : ∀ w x, torusFunction w (field x)=
    torusFunction (fieldWeyl*w*fieldWeyl⁻¹) x

variable (P : FamilySource N FactorFixedLabel component) (D : Source P)

include D in
theorem original_opposition_label (m : ℕ) (hm : (2*m+1).Coprime 12)
    (i : FactorFixedLabel) :
    P.jdJ.conjugationLabel ((P.jdIota P.jdT*P.jdY)^(2*m+1))
      (selectedOpposition P.jdU0 (2*m+1)) i=i := by
  letI : Fintype P.jdW := D.weylFintype
  exact E7IsolatedJordanTransportR36.uniform_label_fixed
    P.jdJ.unipotent D.cover D.restriction_injective D.weylCharacter
    D.torusFunction D.scale D.shift D.uniform_formula
    (P.jdJ.conjugationLabel ((P.jdIota P.jdT*P.jdY)^(2*m+1))
      (selectedOpposition P.jdU0 (2*m+1)))
    (D.opposition m) (D.oppositionWeyl m) (D.opposition_shift m)
    (D.opposition_covariance m hm) (D.opposition_torus m hm) i

include D in
theorem original_field_label (i : FactorFixedLabel) : P.jdFieldLabel i=i := by
  letI : Fintype P.jdW := D.weylFintype
  exact E7IsolatedJordanTransportR36.uniform_label_fixed
    P.jdJ.unipotent D.cover D.restriction_injective D.weylCharacter
    D.torusFunction D.scale D.shift D.uniform_formula
    P.jdFieldLabel D.field D.fieldWeyl D.field_shift D.field_covariance D.field_torus i

theorem original_opposition_projection (i : SingleIndex) (m : ℕ)
    (hm : (2*m+1).Coprime 12) (v : P.jdW) :
    P.jdJ.projection
      (P.jdJ.conjugationLabel ((P.jdIota P.jdT*P.jdY)^(2*m+1))
        (selectedOpposition P.jdU0 (2*m+1)) (singleLabel i)) v=
      P.jdJ.projection (singleLabel i) (D.oppositionWeyl m*v*(D.oppositionWeyl m)⁻¹) := by
  rw [original_opposition_label P D m hm (singleLabel i)]
  exact (P.jdJ.projection_class (singleLabel i) v (D.oppositionWeyl m)).symm

theorem original_field_projection (i : SingleIndex) (v : P.jdW) :
    P.jdJ.projection (P.jdFieldLabel (singleLabel i)) v=
      P.jdJ.projection (singleLabel i) (D.fieldWeyl*v*D.fieldWeyl⁻¹) := by
  rw [original_field_label P D (singleLabel i)]
  exact (P.jdJ.projection_class (singleLabel i) v D.fieldWeyl).symm

set_option pp.maxSteps 20000 in
#check Source
set_option pp.maxSteps 20000 in
#check Source.mk
set_option pp.maxSteps 20000 in
#check original_opposition_label
set_option pp.maxSteps 20000 in
#check original_field_label
set_option pp.maxSteps 20000 in
#check original_opposition_projection
set_option pp.maxSteps 20000 in
#check original_field_projection
end Feit.E7OrderSixOriginalUniformSourceR50
