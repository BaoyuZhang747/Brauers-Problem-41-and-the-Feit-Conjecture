import Feit.B3ConnectedRationalRangesR50
import Feit.MatrixProductConstituentEnumerationR2
import Feit.RepresentationRangeBaseChangeR19
import Feit.PrimitiveMatrixScalarExtensionR2

/-! Select the same original principal constituent before forming its
rational upper. The actual coefficient-field and complex full commutants
are identified by their action on ALL matrix elements, through the actual
ambient scalar-extension equivalence. This derives the selected-range
comparison and trace identity; neither is a source conclusion premise.
Original principal occurrence, full Hecke actions, and field commutation
remain separate original-model obligations. No ten-label count is asserted. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.B3ConnectedOriginalPrincipalR50
open Representation StandardMatrixProductCornerR2
open MatrixProductRangeIrreducibilityR2 RepresentationRangeCarrierR14
open PrimitiveMatrixScalarExtensionR2 CyclicAutomorphismAmbient

variable (K : IntermediateField ℚ ℂ) {G V VC I : Type*}
  [Group G] [Finite G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup VC] [Module ℂ VC]
  [Fintype I] [DecidableEq I] (n : I → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (rho : Representation K G V) (sigma : Representation ℂ G VC)
  (alpha : MatrixProduct (K := K) n ≃ₐ[K] IntertwiningMap rho rho)
  (alphaC : MatrixProduct (K := ℂ) n ≃ₐ[ℂ] IntertwiningMap sigma sigma)
  (E : Representation.Equiv (IntegralReduction.baseChange (k := ℂ) rho) sigma)
  (haction : ∀ a : MatrixProduct (K := K) n,
    E.toLinearEquiv.conj ((alpha a).toLinearMap.baseChange ℂ) =
      (alphaC (coefficientMap n K.subtype a)).toLinearMap)

theorem coefficient_standard (i : I) (j : n i) :
    coefficientMap n K.subtype (standardIdempotent (K := K) n i j) =
      standardIdempotent (K := ℂ) n i j := by
  funext a
  by_cases h : a = i
  · subst a
    simp [coefficientMap, standardIdempotent, diagonalUnit]
  · simp [coefficientMap, standardIdempotent, h, Ne.symm h]

def original_range_comparison (i : I) (j : n i) :
    Representation.Equiv
      (IntegralReduction.baseChange (k := ℂ)
        (imageIdempotent n rho alpha i j).range.toRepresentation)
      (imageIdempotent n sigma alphaC i j).range.toRepresentation :=
  RepresentationRangeBaseChangeR19.literalEquiv rho sigma E
    (imageIdempotent n rho alpha i j) (imageIdempotent_idempotent n rho alpha i j)
    (imageIdempotent n sigma alphaC i j) (imageIdempotent_idempotent n sigma alphaC i j)
    (by simpa only [imageIdempotent, coefficient_standard K n] using
      haction (standardIdempotent (K := K) n i j))

include E haction in
theorem original_constituent_range (j0 : ∀ i, n i)
    (chi : OrdinaryIrreducibleCharacter G)
    (f : IntertwiningMap chi.representation sigma) (hf : f ≠ 0) :
    ∃ i, Nonempty (Representation.Equiv chi.representation
      (IntegralReduction.baseChange (k := ℂ)
        (imageIdempotent n rho alpha i (j0 i)).range.toRepresentation)) := by
  letI := chi.irreducible
  obtain ⟨i, ⟨e⟩⟩ := MatrixProductConstituentEnumerationR2.exists_equivalent_range
    n sigma alphaC j0 chi.representation f hf
  exact ⟨i, ⟨(e.trans (rangeRepresentationEquiv sigma
    (imageIdempotent n sigma alphaC i (j0 i)))).trans
      (original_range_comparison K n rho sigma alpha alphaC E haction i (j0 i)).symm⟩⟩

include E haction in
theorem original_principal_rational_upper (hK : K = ⊥) (j0 : ∀ i, n i)
    (phi : MulAut G) (C : (Module.End K V)ˣ)
    (hcomm : ∀ a : IntertwiningMap rho rho, Commute C.val a.toLinearMap)
    (hcov : ∀ g, C.val * rho g * C.inv = rho (phi g))
    (hperiod : C ^ orderOf phi = 1)
    (chi : OrdinaryIrreducibleCharacter G)
    (f : IntertwiningMap chi.representation sigma) (hf : f ≠ 0) :
    ∃ X : OrdinaryIrreducibleCharacter (Ambient phi),
      X.field = ⊥ ∧ ∀ g, X.character (SemidirectProduct.inl g) = chi.character g := by
  obtain ⟨i, ⟨e⟩⟩ := original_constituent_range K n rho sigma alpha alphaC E haction j0 chi f hf
  apply B3ConnectedRationalRangesR50.original_rational_upper
    K n rho alpha i (j0 i) phi C hcomm hcov hperiod hK chi
  intro g
  exact (congrFun (Representation.char_iso e) g).symm

set_option pp.maxSteps 20000
set_option pp.deepTerms false
#check coefficient_standard
#check original_range_comparison
#check original_constituent_range
#check original_principal_rational_upper

end Feit.B3ConnectedOriginalPrincipalR50
