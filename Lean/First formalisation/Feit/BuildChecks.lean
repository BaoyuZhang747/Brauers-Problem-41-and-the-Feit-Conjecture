import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Pinned dependency API checks

This independent compiler probe checks the exact Mathlib APIs needed by finite
Galois fixed-field arguments, tensor-product character calculations, and scalar
quotients of general linear groups. It prints declaration types and axiom
dependencies for review. It does not assert that the manuscript's projective
correspondence, field-compositum, or finite-group reduction has been proved.
-/

-- Finite Galois correspondence, with finite-dimensional hypotheses visible.
#check IntermediateField.fixedField
#check IntermediateField.fixingSubgroup
#check IntermediateField.fixingSubgroup_fixedField
#check IsGalois.fixedField_fixingSubgroup
#check IsGalois.intermediateFieldEquivSubgroup

-- Actual representation tensor product and its character identity.
#check Representation.tprod
#check Representation.char_tensor
#check Representation.char_iso

-- Projective general linear quotient and its precise scalar kernel.
#check Matrix.ProjGenLinGroup.mk
#check Matrix.ProjGenLinGroup.ker_mk
#check Matrix.ProjGenLinGroup.mk_eq_mk_iff
#check Matrix.ProjGenLinGroup.mk_scalar

#print axioms IsGalois.fixedField_fixingSubgroup
#print axioms Representation.char_tensor
#print axioms Matrix.ProjGenLinGroup.ker_mk
