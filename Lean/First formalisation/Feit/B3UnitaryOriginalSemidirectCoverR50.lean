import Feit.CenterQuotientAutomorphisms
import Feit.B3FaithfulSemidirectR44

/-! The original central Spin quotient extends to the SAME positive-field
semidirect groups. Automorphism descent supplies its cyclic-field map;
normal and generator images, generation and conjugation are derived from
existing native APIs. No ambient cover map or field-order equality is input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3UnitaryOriginalSemidirectCoverR50
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {N S : Type*} [Group N] [Group S]
  (pi : N →* S) (hpi : Function.Surjective pi)
  (hker : pi.ker = Subgroup.center N)
  (phiN : MulAut N) (phiS : MulAut S)
  (hfield : ∀ n, pi (phiN n) = phiS (pi n))

include hfield in
theorem original_descended_field :
    CenterQuotientAutomorphisms.automorphismHom pi hpi hker phiN = phiS := by
  apply MulEquiv.ext
  intro s
  obtain ⟨n,rfl⟩ := hpi s
  exact (CenterQuotientAutomorphisms.automorphismHom_projection pi hpi hker phiN n).trans
    (hfield n)

def fieldMap : Subgroup.zpowers phiN →* Subgroup.zpowers phiS where
  toFun a := ⟨CenterQuotientAutomorphisms.automorphismHom pi hpi hker a.val, by
    obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp a.property
    rw [←hz,map_zpow,original_descended_field pi hpi hker phiN phiS hfield]
    exact Subgroup.zpow_mem_zpowers phiS z⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (CenterQuotientAutomorphisms.automorphismHom pi hpi hker)
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul (CenterQuotientAutomorphisms.automorphismHom pi hpi hker) a.val b.val

theorem fieldMap_generator :
    fieldMap pi hpi hker phiN phiS hfield (generatorAut phiN) = generatorAut phiS := by
  apply Subtype.ext
  exact original_descended_field pi hpi hker phiN phiS hfield

private theorem field_compatible (a : Subgroup.zpowers phiN) :
    pi.comp a.val.toMonoidHom =
      (fieldMap pi hpi hker phiN phiS hfield a).val.toMonoidHom.comp pi := by
  apply MonoidHom.ext
  intro n
  exact (CenterQuotientAutomorphisms.automorphismHom_projection pi hpi hker a.val n).symm

def cover : Ambient phiN →* Ambient phiS :=
  SemidirectProduct.map pi (fieldMap pi hpi hker phiN phiS hfield)
    (field_compatible pi hpi hker phiN phiS hfield)

theorem cover_normal (n : N) :
    cover pi hpi hker phiN phiS hfield (normalEquiv phiN n : Ambient phiN) =
      (normalEquiv phiS (pi n) : Ambient phiS) :=
  SemidirectProduct.map_inl pi (fieldMap pi hpi hker phiN phiS hfield)
    (field_compatible pi hpi hker phiN phiS hfield) n

theorem cover_generator :
    cover pi hpi hker phiN phiS hfield (generatorElement phiN) =
      generatorElement phiS := by
  exact (SemidirectProduct.map_inr pi (fieldMap pi hpi hker phiN phiS hfield)
    (field_compatible pi hpi hker phiN phiS hfield) (generatorAut phiN)).trans
      (congrArg (SemidirectProduct.inr : Subgroup.zpowers phiS →* Ambient phiS)
        (fieldMap_generator pi hpi hker phiN phiS hfield))

theorem original_normal_generator [Finite N] :
    normal phiN ⊔ Subgroup.zpowers (generatorElement phiN) = ⊤ := by
  letI : Fintype N := Fintype.ofFinite N
  exact (B3FaithfulSemidirectR44.complement phiN).sup_eq_top

theorem original_generator_conjugation (n : N) :
    (normalEquiv phiN (phiN n) : Ambient phiN) =
      generatorElement phiN * (normalEquiv phiN n : Ambient phiN) *
        (generatorElement phiN)⁻¹ := by
  have he := congrArg (fun x : normal phiN => (x : Ambient phiN))
    (CyclicAutomorphismAmbient.conjugation_generator phiN n)
  change generatorElement phiN * (normalEquiv phiN n : Ambient phiN) *
    (generatorElement phiN)⁻¹ = (normalEquiv phiN (phiN n) : Ambient phiN) at he
  exact he.symm

set_option pp.maxSteps 20000 in
#check original_descended_field
set_option pp.maxSteps 20000 in
#check fieldMap
set_option pp.maxSteps 20000 in
#check fieldMap_generator
set_option pp.maxSteps 20000 in
#check cover
set_option pp.maxSteps 20000 in
#check cover_normal
set_option pp.maxSteps 20000 in
#check cover_generator
set_option pp.maxSteps 20000 in
#check original_normal_generator
set_option pp.maxSteps 20000 in
#check original_generator_conjugation
end Feit.B3UnitaryOriginalSemidirectCoverR50
