import Feit.MatrixProductRangeIrreducibilityR2
import Feit.RepresentationRangeCarrierR14
import Feit.CommutantRangeExtensionR18
import Feit.OrdinaryCoordinates
import Feit.FiniteCyclotomicRealisation
import Feit.WreathTensorIrreducibility

/-! B3 connected Step 2: the same Hecke matrix ranges carry the
original field operator. Absolute normal irreducibility is derived from the
full split commutant, and trace base change bounds the upper field by the
coefficient field. At the bottom coefficient field this is exactly Q.
No upper irreducibility, character field or extension is an input.
The original induced model, full commutant identification and field-operator
commutation/covariance/period must be supplied by their native source joins.
This module does not assert a ten-label census or the whole proposition. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.B3ConnectedRationalRangesR50
open Representation StandardMatrixProductCornerR2
open MatrixProductRangeIrreducibilityR2 RepresentationRangeCarrierR14
open CyclicAutomorphismAmbient

private theorem irreducible_transport {K G V W : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {rho : Representation K G V} {tau : Representation K G W}
    [IsIrreducible rho] (e : Representation.Equiv rho tau) : IsIrreducible tau := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  let f := IntertwiningMap.equivLinearMapAsModule rho tau e.toIntertwiningMap
  exact (f.isSimpleModule_iff_of_bijective e.bijective).mp inferInstance

variable (K : IntermediateField ℚ ℂ) {G V I : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype I] [DecidableEq I] (n : I → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (rho : Representation K G V)
  (alpha : MatrixProduct (K := K) n ≃ₐ[K] IntertwiningMap rho rho)
  (i : I) (j : n i)

local notation "u" => imageIdempotent n rho alpha i j
local notation "W" => LinearMap.range
  (IntertwiningMap.toLinearMap (imageIdempotent n rho alpha i j))

theorem original_range_absolute (L : Type*) [Field L] [Algebra K L] :
    IsIrreducible (IntegralReduction.baseChange (k := L) (u).range.toRepresentation) := by
  letI := range_absolutely_irreducible n rho alpha i j L
  exact irreducible_transport (IntegralReduction.baseChangeEquiv (F := L)
    (rangeRepresentationEquiv rho u))

variable (phi : MulAut G) (C : (Module.End K V)ˣ)
  (hcomm : ∀ a : IntertwiningMap rho rho, Commute C.val a.toLinearMap)
  (hcov : ∀ g, C.val * rho g * C.inv = rho (phi g))
  (hperiod : C ^ orderOf phi = 1)

def rationalExtension : Representation K (Ambient phi) W :=
  CommutantRangeExtensionR18.extension rho C hcomm phi hcov hperiod u

local notation "RQ" => rationalExtension K n rho alpha i j phi C hcomm hcov hperiod

theorem rationalExtension_restrict :
    (RQ).comp (SemidirectProduct.inl : G →* Ambient phi) = (u).range.toRepresentation := by
  apply MonoidHom.ext
  intro g
  exact CommutantRangeExtensionR18.extension_inl rho C hcomm phi hcov hperiod u g

def complexExtension : Representation ℂ (Ambient phi) (ℂ ⊗[K] W) :=
  IntegralReduction.baseChange (k := ℂ) RQ

local notation "RC" => complexExtension K n rho alpha i j phi C hcomm hcov hperiod

theorem complexExtension_restrict :
    (RC).comp (SemidirectProduct.inl : G →* Ambient phi) =
      IntegralReduction.baseChange (k := ℂ) (u).range.toRepresentation := by
  change (IntegralReduction.baseChange (k := ℂ) RQ).comp _ = _
  rw [← IntegralReduction.baseChange_comp, rationalExtension_restrict]
  rfl

theorem complexExtension_irreducible : IsIrreducible RC := by
  letI : IsIrreducible ((RC).comp (SemidirectProduct.inl : G →* Ambient phi)) :=
    (complexExtension_restrict K n rho alpha i j phi C hcomm hcov hperiod).symm ▸
      original_range_absolute K n rho alpha i j ℂ
  exact WreathTensor.irreducible_of_comp RC (SemidirectProduct.inl : G →* Ambient phi)

def upperCharacter : OrdinaryIrreducibleCharacter (Ambient phi) :=
  OrdinaryIrreducibleCharacter.ofRepresentation RC
    (complexExtension_irreducible K n rho alpha i j phi C hcomm hcov hperiod)

local notation "X" => upperCharacter K n rho alpha i j phi C hcomm hcov hperiod

theorem upperCharacter_value (a : Ambient phi) :
    (X).character a = algebraMap K ℂ ((RQ).character a) :=
  (congrFun (OrdinaryIrreducibleCharacter.ofRepresentation_character RC
    (complexExtension_irreducible K n rho alpha i j phi C hcomm hcov hperiod)) a).trans
      (LinearMap.trace_baseChange (RQ a) ℂ)

theorem upperCharacter_field_le : (X).field ≤ K := by
  apply characterField_le_iff.mpr
  intro a
  rw [upperCharacter_value]
  exact ((RQ).character a).property

theorem upperCharacter_field (hK : K = ⊥) : (X).field = ⊥ := by
  apply le_antisymm ?_ bot_le
  calc
    (X).field ≤ K := upperCharacter_field_le K n rho alpha i j phi C hcomm hcov hperiod
    _ = ⊥ := hK

theorem upperCharacter_inl (g : G) :
    (X).character (SemidirectProduct.inl g) =
      (IntegralReduction.baseChange (k := ℂ) (u).range.toRepresentation).character g := by
  have h := congrArg (fun R : Representation ℂ G (ℂ ⊗[K] W) => R.character g)
    (complexExtension_restrict K n rho alpha i j phi C hcomm hcov hperiod)
  exact (congrFun (OrdinaryIrreducibleCharacter.ofRepresentation_character RC
    (complexExtension_irreducible K n rho alpha i j phi C hcomm hcov hperiod))
      (SemidirectProduct.inl g)).trans h

include hcomm hcov hperiod in
theorem original_rational_upper (hK : K = ⊥) (chi : OrdinaryIrreducibleCharacter G)
    (hchi : ∀ g, (IntegralReduction.baseChange (k := ℂ)
      (u).range.toRepresentation).character g = chi.character g) :
    ∃ Xi : OrdinaryIrreducibleCharacter (Ambient phi),
      Xi.field = ⊥ ∧ ∀ g, Xi.character (SemidirectProduct.inl g) = chi.character g := by
  exact ⟨X, upperCharacter_field K n rho alpha i j phi C hcomm hcov hperiod hK,
    fun g => (upperCharacter_inl K n rho alpha i j phi C hcomm hcov hperiod g).trans (hchi g)⟩

set_option pp.maxSteps 20000
set_option pp.deepTerms false
#check original_range_absolute
#check rationalExtension
#check rationalExtension_restrict
#check complexExtension
#check complexExtension_restrict
#check complexExtension_irreducible
#check upperCharacter
#check upperCharacter_value
#check upperCharacter_field_le
#check upperCharacter_field
#check upperCharacter_inl
#check original_rational_upper

end Feit.B3ConnectedRationalRangesR50
