import Feit.B3LinearAbsoluteRangesR46
import Feit.WreathTensorIrreducibility
import Feit.OrdinaryCoordinates

/-! The same coefficient-field sign range produces an actual ordinary
upper character on the field-automorphism extension. Absolute irreducibility
of its original normal range implies irreducibility after scalar extension;
the actual coefficient model gives the upper character-field bound.
No ordinary extension, irreducibility or character-field output is assumed.
The original rational HL dictionary, same coefficient comparison and the
three-partition Jordan identification remain separate source applications. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalUpperModelR48
open Representation B3LinearSignProjectorsR46 CommutantRangeExtensionR18
open CyclicAutomorphismAmbient

variable (K : IntermediateField ℚ ℂ)
  {G V A n : Type*} [Group G] [Finite G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Ring A] [Algebra K A]
  [Fintype n] [DecidableEq n]
  (rho : Representation K G V) (alpha : A ≃ₐ[K] IntertwiningMap rho rho)
  (eta : Matrix n n K →ₐ[K] A) (i : n) (c : A)
  (hc : c*c=1) (hcomm : ∀ M, Commute (eta M) c)
  (hspan : ∀ x : A, ∃ M N : Matrix n n K, x=eta M+eta N*c)
  (hind : ∀ M N : Matrix n n K, eta M+eta N*c=0 → M=0 ∧ N=0)
  (Phi : (Module.End K V)ˣ)
  (hPhi : ∀ e : IntertwiningMap rho rho, Commute Phi.val e.toLinearMap)
  (phi : MulAut G) (hcov : ∀ g, Phi.val*rho g*Phi.inv=rho (phi g))
  (hpow : Phi ^ orderOf phi = 1)

abbrev rangeModel := (alpha (originalProjector eta i c)).range.toRepresentation
abbrev upperModel := extension rho Phi hPhi phi hcov hpow (alpha (originalProjector eta i c))

theorem complex_upper_restriction :
    (IntegralReduction.baseChange (k := ℂ) (upperModel K rho alpha eta i c Phi hPhi phi hcov hpow)).comp
      SemidirectProduct.inl = IntegralReduction.baseChange (k := ℂ) (rangeModel K rho alpha eta i c) := by
  apply MonoidHom.ext
  intro g
  change (upperModel K rho alpha eta i c Phi hPhi phi hcov hpow (SemidirectProduct.inl g)).baseChange ℂ = _
  rw [extension_inl]
  rfl

include hc hcomm hspan hind in
theorem complex_upper_irreducible :
    IsIrreducible (IntegralReduction.baseChange (k := ℂ)
      (upperModel K rho alpha eta i c Phi hPhi phi hcov hpow)) := by
  have hi := B3LinearAbsoluteRangesR46.original_range_absolutely_irreducible
    rho alpha eta i c hc hcomm hspan hind ℂ
  letI : IsIrreducible ((IntegralReduction.baseChange (k := ℂ)
      (upperModel K rho alpha eta i c Phi hPhi phi hcov hpow)).comp SemidirectProduct.inl) :=
    (complex_upper_restriction K rho alpha eta i c Phi hPhi phi hcov hpow).symm ▸ hi
  exact WreathTensor.irreducible_of_comp _ SemidirectProduct.inl

def upper : OrdinaryIrreducibleCharacter (Ambient phi) :=
  OrdinaryIrreducibleCharacter.ofRepresentation
    (IntegralReduction.baseChange (k := ℂ) (upperModel K rho alpha eta i c Phi hPhi phi hcov hpow))
    (complex_upper_irreducible K rho alpha eta i c hc hcomm hspan hind Phi hPhi phi hcov hpow)

theorem upper_field_le :
    (upper K rho alpha eta i c hc hcomm hspan hind Phi hPhi phi hcov hpow).field ≤ K := by
  apply characterField_le_iff.mpr
  intro g
  rw [upper, OrdinaryIrreducibleCharacter.ofRepresentation_character]
  have hh : (IntegralReduction.baseChange (k := ℂ)
      (upperModel K rho alpha eta i c Phi hPhi phi hcov hpow)).character g =
      algebraMap K ℂ ((upperModel K rho alpha eta i c Phi hPhi phi hcov hpow).character g) :=
    LinearMap.trace_baseChange _ ℂ
  rw [hh]
  exact ((upperModel K rho alpha eta i c Phi hPhi phi hcov hpow).character g).property

theorem upper_restrict (g : G) :
    (upper K rho alpha eta i c hc hcomm hspan hind Phi hPhi phi hcov hpow).character
      (SemidirectProduct.inl g) =
      (IntegralReduction.baseChange (k := ℂ) (rangeModel K rho alpha eta i c)).character g := by
  rw [upper, OrdinaryIrreducibleCharacter.ofRepresentation_character]
  exact congrArg (fun R => Representation.character R g)
    (complex_upper_restriction K rho alpha eta i c Phi hPhi phi hcov hpow)

end Feit.B3LinearOriginalUpperModelR48
