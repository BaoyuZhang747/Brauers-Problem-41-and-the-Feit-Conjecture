import Feit.E7MixedOriginalFullCoverR50
import Feit.E7MixedOriginalCanonicalActorR50
import Feit.B3FaithfulSemidirectR44
import Feit.E7DiagonalE6DerivedR44

/-! Literal fixed-branch coordinates in the original adjoint-by-field group.
The adjoint and derived copies, split complement and field square are
canonical. The full action is derived from the established inner/field/
diagonal normal form and actual diagonal lift; its centralizer is derived
from faithfulness of that SAME natural action. The original cover is reused.
No matched result, full image or centralizer conclusion is a source premise.
Original finite E7/root/Levi/Jordan applicability remains separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7FixedOriginalCoordinatesR50
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7MixedOriginalCanonicalActorR50

variable {D : Type} [Group D] [Fintype D] (phi : MulAut D)

local instance : Fintype (commutator D) := Fintype.ofFinite _

def derived : Subgroup (Ambient phi) :=
  (commutator D).map (SemidirectProduct.inl : D →* Ambient phi)

instance derived_normal : (derived phi).Normal := by
  have he : derived phi=⁅normal phi,normal phi⁆ := by
    unfold derived
    rw [map_commutator_eq,SemidirectProduct.range_inl_eq_ker_rightHom]
    rfl
  rw [he]
  infer_instance

def adjointEquiv : D ≃* normal phi := normalEquiv phi

def derivedEquiv : commutator D ≃* derived phi :=
  (commutator D).equivMapOfInjective SemidirectProduct.inl
    SemidirectProduct.inl_injective

@[simp] theorem derivedEquiv_val (s : commutator D) :
    (derivedEquiv phi s : Ambient phi)=SemidirectProduct.inl (s : D) := rfl

theorem inclusion_square (s : commutator D) :
    (adjointEquiv phi (s : D) : Ambient phi)=(derivedEquiv phi s : Ambient phi) := rfl

theorem field_square (d : D) :
    adjointEquiv phi (phi d)=
      MulAut.conjNormal (generatorElement phi) (adjointEquiv phi d) :=
  (conjugation_generator phi d).symm

theorem split_complement :
    (normal phi).IsComplement' (Subgroup.zpowers (generatorElement phi)) :=
  B3FaithfulSemidirectR44.complement phi

def naturalAction : Ambient phi →* MulAut (commutator D) :=
  B3CoverFieldActionR44.action (derived phi) (derivedEquiv phi)

theorem derived_field_square (s : commutator D) :
    (derivedEquiv phi (phiS phi s) : Ambient phi)=
      generatorElement phi*(derivedEquiv phi s : Ambient phi)*(generatorElement phi)⁻¹ := by
  exact congrArg (fun x : normal phi => (x : Ambient phi)) (field_square phi (s : D))

theorem derived_diagonal_square (delta : MulAut (commutator D)) (d : D)
    (hd : ∀ s : commutator D, d*(s : D)*d⁻¹=(delta s : D))
    (s : commutator D) :
    (derivedEquiv phi (delta s) : Ambient phi)=
      SemidirectProduct.inl d*(derivedEquiv phi s : Ambient phi)*
        (SemidirectProduct.inl d)⁻¹ := by
  rw [derivedEquiv_val,derivedEquiv_val,←hd s]
  simp only [map_mul,map_inv]

theorem original_full_action (delta : MulAut (commutator D)) (d : D)
    (hd : ∀ s : commutator D, d*(s : D)*d⁻¹=(delta s : D))
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm (phiS phi) delta) :
    Function.Surjective (conjugationAction (derived phi)) := by
  have htop := E7OrderSixOriginalFullActorR48.original_action_top
    (derived phi) (derivedEquiv phi) (phiS phi) delta hform
    (generatorElement phi) (SemidirectProduct.inl d)
    (derived_field_square phi) (derived_diagonal_square phi delta d hd)
  exact E7MixedOriginalFullCoverR50.original_action_surjective (derivedEquiv phi) htop

theorem original_centralizer
    (hfaithful : Function.Injective (naturalAction phi)) :
    Subgroup.centralizer (derived phi : Set (Ambient phi))=⊥ := by
  rw [←conjugationAction_ker,MonoidHom.ker_eq_bot_iff]
  intro x y hxy
  apply hfaithful
  change (MulAut.congr (derivedEquiv phi).symm) (conjugationAction (derived phi) x)=
    (MulAut.congr (derivedEquiv phi).symm) (conjugationAction (derived phi) y)
  exact congrArg (MulAut.congr (derivedEquiv phi).symm) hxy

variable {U : Type} [Group U] [Finite U]
  (C : UniversalPerfectCentralCover U (commutator D))
  (hS : Subgroup.center (commutator D)=⊥)

def modelCover : UniversalPerfectCentralCover U (derived phi) :=
  E7MixedOriginalFullCoverR50.originalCover (derivedEquiv phi) C hS

theorem cover_square (n : U) :
    derivedEquiv phi (C.projection n)=(modelCover phi C hS).projection n := rfl

include hS in
theorem derived_center : Subgroup.center (derived phi)=⊥ :=
  E7MixedOriginalFullCoverR50.original_normal_center (derivedEquiv phi) hS

set_option pp.maxSteps 20000 in
#check derived_normal
#check inclusion_square
#check field_square
#check split_complement
#check original_full_action
#check original_centralizer
#check cover_square
#check derived_center
end Feit.E7FixedOriginalCoordinatesR50
