import Feit.E7FaithfulOriginalProjectiveAmbientR50
import Feit.E7FaithfulOriginalScalarCentralizerR50

/-! Scalar coordinates of the faithful original regular-cover centralizer.
The literal original cover and embedding square derive the projective image;
the scalar centre supplies commutation only with the normal subgroup.
Faithfulness is the established natural adjoint-by-field action. No ambient
centralizer, inverse scalar, or parent-character scalar outcome is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7FaithfulOriginalCentralGeometryR50
open CyclicAutomorphismAmbient E7FixedOriginalCoordinatesR50
open E7FaithfulOriginalProjectiveAmbientR50 SemidirectProduct

variable {H D C N : Type} [Group H] [Group D] [Fintype D] [Group C] [Group N]
  (pi : H →* D) (phiH : MulAut H) (phiD : MulAut D)
  (f : ℕ) (hH : orderOf phiH=f) (hD : orderOf phiD=f)
  (hfield : ∀ x, pi (phiH x)=phiD (pi x))
  (M : Subgroup (Ambient phiH)) (eN : N ≃* M) (embedding : N →* H)
  (hCopy : ∀ n : N, (eN n : Ambient phiH)=inl (embedding n))
  (cover : N →* commutator D) (hcover : Function.Surjective cover)
  (hsquare : ∀ n : N, pi (embedding n)=(cover n : D))
  (k : C →* Subgroup.center H) (hk : Function.Injective k)

def scalarH : C →* H := (Subgroup.center H).subtype.comp k

def ambientScalar : C →* Ambient phiH :=
  (inl : H →* Ambient phiH).comp (scalarH k)

include hCopy hcover hsquare in
theorem original_projective_image :
    M.map (projection pi phiH phiD f hH hD hfield)=derived phiD := by
  change M.map (projection pi phiH phiD f hH hD hfield)=
    (commutator D).map (inl : D →* Ambient phiD)
  ext w
  constructor
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨n,hn⟩ := eN.surjective ⟨m,hm⟩
    have he : inl (embedding n)=m :=
      (hCopy n).symm.trans (congrArg Subtype.val hn)
    rw [←he,projection_inl,hsquare]
    exact Subgroup.mem_map.mpr ⟨cover n,(cover n).property,rfl⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨n,hn⟩ := hcover ⟨s,hs⟩
    refine Subgroup.mem_map.mpr ⟨eN n,(eN n).property,?_⟩
    rw [hCopy,projection_inl,hsquare]
    exact congrArg inl (congrArg Subtype.val hn)

include hCopy in
theorem original_scalar_commute (c : C) (m : Ambient phiH) (hm : m∈M) :
    Commute (ambientScalar phiH k c) m := by
  obtain ⟨n,hn⟩ := eN.surjective ⟨m,hm⟩
  have he : inl (embedding n)=m :=
    (hCopy n).symm.trans (congrArg Subtype.val hn)
  rw [←he]
  change (inl (scalarH k c) : Ambient phiH)*inl (embedding n)=inl (embedding n)*inl (scalarH k c)
  rw [←map_mul,←map_mul]
  exact congrArg inl (Subgroup.mem_center_iff.mp (k c).property (embedding n)).symm

include hk in
theorem ambientScalar_injective : Function.Injective (ambientScalar phiH k) := by
  intro x y hxy
  apply hk
  apply Subtype.val_injective
  exact SemidirectProduct.inl_injective hxy

variable (hker : pi.ker=(scalarH k).range)
  (hfaithful : Function.Injective (naturalAction phiD))

include hfaithful in
theorem original_projective_action_faithful :
    Function.Injective (conjugationAction (derived phiD)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [conjugationAction_ker,E7FixedOriginalCoordinatesR50.original_centralizer phiD hfaithful]

include f hH hD hfield hCopy hcover hsquare hker hfaithful in
theorem original_centralizer :
    Subgroup.centralizer (M : Set (Ambient phiH))=(ambientScalar phiH k).range :=
  E7FaithfulOriginalScalarCentralizerR50.original_centralizer
    (projection pi phiH phiD f hH hD hfield) M (derived phiD)
    (original_projective_image pi phiH phiD f hH hD hfield M eN embedding hCopy cover hcover hsquare)
    (original_projective_action_faithful phiD hfaithful) (ambientScalar phiH k)
    (projection_scalar_kernel pi phiH phiD f hH hD hfield (scalarH k) hker)
    (original_scalar_commute phiH M eN embedding hCopy k)

def scalarEquiv : C ≃* Subgroup.centralizer (M : Set (Ambient phiH)) :=
  E7FaithfulOriginalScalarCentralizerR50.scalarEquiv
    (projection pi phiH phiD f hH hD hfield) M (derived phiD)
    (original_projective_image pi phiH phiD f hH hD hfield M eN embedding hCopy cover hcover hsquare)
    (original_projective_action_faithful phiD hfaithful) (ambientScalar phiH k)
    (ambientScalar_injective phiH k hk)
    (projection_scalar_kernel pi phiH phiD f hH hD hfield (scalarH k) hker)
    (original_scalar_commute phiH M eN embedding hCopy k)

def scalar : Subgroup.centralizer (M : Set (Ambient phiH)) →* C :=
  (scalarEquiv pi phiH phiD f hH hD hfield M eN embedding hCopy cover hcover hsquare
    k hk hker hfaithful).symm.toMonoidHom

def centralRegular : Subgroup.centralizer (M : Set (Ambient phiH)) →* H :=
  (scalarH k).comp (scalar pi phiH phiD f hH hD hfield M eN embedding hCopy
    cover hcover hsquare k hk hker hfaithful)

theorem centralRegular_apply (z : Subgroup.centralizer (M : Set (Ambient phiH))) :
    centralRegular pi phiH phiD f hH hD hfield M eN embedding hCopy cover hcover hsquare
      k hk hker hfaithful z=
    scalarH k (scalar pi phiH phiD f hH hD hfield M eN embedding hCopy cover hcover hsquare
      k hk hker hfaithful z) := rfl

theorem original_scalar (z : Subgroup.centralizer (M : Set (Ambient phiH))) :
    inl (scalarH k (scalar pi phiH phiD f hH hD hfield M eN embedding hCopy cover hcover hsquare
      k hk hker hfaithful z))=(z : Ambient phiH) := by
  exact congrArg Subtype.val
    ((scalarEquiv pi phiH phiD f hH hD hfield M eN embedding hCopy cover hcover hsquare
      k hk hker hfaithful).apply_symm_apply z)

theorem original_central_in (z : Subgroup.centralizer (M : Set (Ambient phiH))) :
    inl (centralRegular pi phiH phiD f hH hD hfield M eN embedding hCopy cover hcover hsquare
      k hk hker hfaithful z)=(z : Ambient phiH) :=
  original_scalar pi phiH phiD f hH hD hfield M eN embedding hCopy cover hcover hsquare
    k hk hker hfaithful z

set_option pp.maxSteps 20000 in
#check scalarH
#check ambientScalar
#check original_projective_image
#check original_scalar_commute
#check ambientScalar_injective
#check original_projective_action_faithful
#check original_centralizer
#check scalarEquiv
#check scalar
#check centralRegular
#check centralRegular_apply
#check original_scalar
#check original_central_in
end Feit.E7FaithfulOriginalCentralGeometryR50
