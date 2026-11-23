import Feit.CyclicLiftLeviInflationExplicitR25
import Feit.CyclicLiftCoinductionR25
import Feit.CarterOriginalFieldOperatorR25
import Feit.CyclicAmbientEquivalenceR14

/-! The prescribed Levi extension is inflated to the actual parabolic cyclic
carrier. Its ambient coinduction is the SAME original field-operator extension,
through literal restriction at inl. No ambient representation is reselected. -/
noncomputable section
namespace Feit.CarterOriginalAmbientCoinductionR25
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicAutomorphismAmbient (Ambient generatorAut)
open CyclicLiftSourceTransportR14 (lowerHom sourceUnit)
open CyclicLiftQuotientR14 (carrier generator)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)

def sourceInflation :
    Representation ℂ (carrier F.phi (C.parabolic b J) 1) (Fin d → ℂ) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  exact CyclicLiftLeviInflationExplicitR25.inflation F.phi
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    (F.parabolic_map b J) (F.levi_map J) (F.radical_map b J) Xi

theorem sourceInflation_generator :
    sourceInflation C hgeo F J hJ Xi (generator F.phi (C.parabolic b J) 1) =
      Xi (generator F.phi (C.levi J) 1) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  exact CyclicLiftLeviInflationExplicitR25.inflation_generator F.phi
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    (F.parabolic_map b J) (F.levi_map J) (F.radical_map b J) Xi

include hext in
theorem sourceInflation_lowerHom (p : C.parabolic b J) :
    sourceInflation C hgeo F J hJ Xi (lowerHom F.phi (C.parabolic b J) 1 p) =
      standardInflated C hgeo J hJ rho p := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  exact CyclicLiftLeviInflationExplicitR25.inflation_lowerHom F.phi
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    (F.parabolic_map b J) (F.levi_map J) (F.radical_map b J) Xi rho hext p

include hext in
theorem sourceInflation_restriction :
    (sourceInflation C hgeo F J hJ Xi).comp (lowerHom F.phi (C.parabolic b J) 1) =
      standardInflated C hgeo J hJ rho := by
  apply MonoidHom.ext
  exact sourceInflation_lowerHom C hgeo F J hJ rho Xi hext

def restrictionEquiv :
    Representation.coindV (carrier F.phi (C.parabolic b J) 1).subtype
        (sourceInflation C hgeo F J hJ Xi) ≃ₗ[ℂ]
      standardInducedSpace C hgeo J hJ rho :=
  (CyclicLiftCoinductionR25.restrictionEquiv F.phi (C.parabolic b J)
    (F.parabolic_map b J) (sourceInflation C hgeo F J hJ Xi)).trans
      (LinearEquiv.ofEq _ _ (congrArg (Representation.coindV (C.parabolic b J).subtype)
        (sourceInflation_restriction C hgeo F J hJ rho Xi hext)))

theorem restrictionEquiv_apply
    (f : Representation.coindV (carrier F.phi (C.parabolic b J) 1).subtype
      (sourceInflation C hgeo F J hJ Xi)) (x : G) :
    (restrictionEquiv C hgeo F J hJ rho Xi hext f).val x =
      f.val (SemidirectProduct.inl x) := rfl

theorem restriction_normal (g : G)
    (f : Representation.coindV (carrier F.phi (C.parabolic b J) 1).subtype
      (sourceInflation C hgeo F J hJ Xi)) :
    restrictionEquiv C hgeo F J hJ rho Xi hext
      (Representation.coind (carrier F.phi (C.parabolic b J) 1).subtype
        (sourceInflation C hgeo F J hJ Xi) (SemidirectProduct.inl g) f) =
      CarterOriginalFieldOperatorR25.extension C hgeo F J hJ rho Xi hext
        (SemidirectProduct.inl g) (restrictionEquiv C hgeo F J hJ rho Xi hext f) := by
  rw [CarterOriginalFieldOperatorR25.extension_inl]
  apply Subtype.ext
  funext x
  change f.val (SemidirectProduct.inl x * SemidirectProduct.inl g) =
    f.val (SemidirectProduct.inl (x * g))
  rw [map_mul]

theorem restriction_generator
    (f : Representation.coindV (carrier F.phi (C.parabolic b J) 1).subtype
      (sourceInflation C hgeo F J hJ Xi)) :
    restrictionEquiv C hgeo F J hJ rho Xi hext
      (Representation.coind (carrier F.phi (C.parabolic b J) 1).subtype
        (sourceInflation C hgeo F J hJ Xi)
        (CyclicAutomorphismRepresentationR14.generatorElement F.phi) f) =
      CarterOriginalFieldOperatorR25.extension C hgeo F J hJ rho Xi hext
        (CyclicAutomorphismRepresentationR14.generatorElement F.phi)
        (restrictionEquiv C hgeo F J hJ rho Xi hext f) := by
  rw [CarterOriginalFieldOperatorR25.extension_generator]
  apply Subtype.ext
  funext x
  rw [CarterOriginalFieldOperatorR25.field_value]
  change f.val (SemidirectProduct.inl x * SemidirectProduct.inr (generatorAut F.phi)) =
    (sourceUnit F.phi (C.levi J) 1 Xi).val (f.val (SemidirectProduct.inl (F.phi.symm x)))
  have h := CyclicLiftCoinductionR25.restriction_generator_apply F.phi (C.parabolic b J)
    (F.parabolic_map b J) (sourceInflation C hgeo F J hJ Xi) f x
  change f.val (SemidirectProduct.inl x * SemidirectProduct.inr (generatorAut F.phi)) =
    sourceInflation C hgeo F J hJ Xi (generator F.phi (C.parabolic b J) 1)
      (f.val (SemidirectProduct.inl (F.phi.symm x))) at h
  rw [sourceInflation_generator] at h
  exact h

def coinductionEquiv :
    Representation.Equiv
      (Representation.coind (carrier F.phi (C.parabolic b J) 1).subtype
        (sourceInflation C hgeo F J hJ Xi))
      (CarterOriginalFieldOperatorR25.extension C hgeo F J hJ rho Xi hext) :=
  CyclicAmbientEquivalenceR14.equiv F.phi _ _
    (restrictionEquiv C hgeo F J hJ rho Xi hext)
    (restriction_normal C hgeo F J hJ rho Xi hext)
    (restriction_generator C hgeo F J hJ rho Xi hext)

theorem coinductionEquiv_apply
    (f : Representation.coindV (carrier F.phi (C.parabolic b J) 1).subtype
      (sourceInflation C hgeo F J hJ Xi)) (x : G) :
    (coinductionEquiv C hgeo F J hJ rho Xi hext f).val x =
      f.val (SemidirectProduct.inl x) := rfl

end Feit.CarterOriginalAmbientCoinductionR25
