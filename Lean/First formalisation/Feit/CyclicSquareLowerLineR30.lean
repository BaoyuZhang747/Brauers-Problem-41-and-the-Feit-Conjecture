import Feit.CyclicSquareAmbientR19
import Feit.MatchedSurjectivePullback
import Feit.LinearCharacterGalois

/-! Restrict the SAME lower line to the literal square subgroup. The normal
group and lower intersection retain their actual identification. Geometry is
reused through the existing surjective-normal pullback theorem; no new lower
character or matching assertion is an input. This is the nonstable F4 bridge. -/
noncomputable section
namespace Feit.CyclicSquareLowerLineR30
open CyclicAutomorphismAmbient CyclicSquareAmbientR19 MatchedSurjectivePullback
open CyclicAutomorphismRepresentationR14

variable {S : Type*} [Group S] (phi : MulAut S)

theorem normal_le : normal (phi ^ 2) ≤ (normal phi).comap (inclusion phi) := by
  intro a ha
  change (inclusion phi a).right = 1
  apply Subtype.ext
  exact congrArg (fun t : Subgroup.zpowers (phi ^ 2) => (t : MulAut S)) ha

theorem normal_surjective : Function.Surjective
    (normalMap (inclusion phi) (normal (phi ^ 2)) (normal phi) (normal_le phi)) := by
  intro n
  refine ⟨normalEquiv (phi ^ 2) n.val.left, ?_⟩
  apply Subtype.ext
  change inclusion phi (SemidirectProduct.inl n.val.left) = n.val
  rw [inclusion_inl]
  apply SemidirectProduct.ext
  · rfl
  · exact n.property.symm

variable (H : Subgroup (Ambient phi))

abbrev lower : Subgroup (Ambient (phi ^ 2)) := H.comap (inclusion phi)

theorem geometry (P : MatchedPairGeometry (normal phi) H) :
    MatchedPairGeometry (normal (phi ^ 2)) (lower phi H) :=
  MatchedSurjectivePullback.geometry (inclusion phi) (normal (phi ^ 2))
    (normal phi) H P (normal_le phi) (normal_surjective phi)

def intersectionEquiv :
    (normal (phi ^ 2) ⊓ lower phi H : Subgroup (Ambient (phi ^ 2))) ≃*
      (normal phi ⊓ H : Subgroup (Ambient phi)) :=
  MulEquiv.ofBijective
    (intersectionMap (inclusion phi) (normal (phi ^ 2)) (normal phi) H (normal_le phi))
    ⟨by
      intro a b hab
      apply Subtype.ext
      exact inclusion_injective phi (congrArg Subtype.val hab),
      intersectionMap_surjective (inclusion phi) (normal (phi ^ 2)) (normal phi) H
        (normal_le phi) (normal_surjective phi)⟩

def line (Y : H →* ℂˣ) : lower phi H →* ℂˣ :=
  Y.comp (lowerMap (inclusion phi) H)

theorem line_normal_value (Y : H →* ℂˣ)
    (a : (normal (phi ^ 2) ⊓ lower phi H : Subgroup (Ambient (phi ^ 2)))) :
    line phi H Y ⟨a.val, a.property.2⟩ =
      Y ⟨(intersectionEquiv phi H a).val, (intersectionEquiv phi H a).property.2⟩ := rfl

theorem line_normal_field (Y : H →* ℂˣ) :
    characterField (fun a : (normal (phi ^ 2) ⊓ lower phi H : Subgroup (Ambient (phi ^ 2))) =>
      (line phi H Y ⟨a.val, a.property.2⟩ : ℂ)) =
    characterField (fun a : (normal phi ⊓ H : Subgroup (Ambient phi)) => (Y ⟨a.val, a.property.2⟩ : ℂ)) :=
  characterField_comp_eq_of_surjective
    (fun a : (normal phi ⊓ H : Subgroup (Ambient phi)) => (Y ⟨a.val, a.property.2⟩ : ℂ))
    (intersectionEquiv phi H) (intersectionEquiv phi H).surjective

variable (hg : generatorElement phi ∈ H)

def squareGenerator : lower phi H :=
  ⟨generatorElement (phi ^ 2), by
    change inclusion phi (generatorElement (phi ^ 2)) ∈ H
    rw [inclusion_generator]
    exact H.pow_mem hg 2⟩

theorem line_generator (Y : H →* ℂˣ) :
    line phi H Y (squareGenerator phi H hg) = Y ⟨generatorElement phi, hg⟩ ^ 2 := by
  change Y (lowerMap (inclusion phi) H (squareGenerator phi H hg)) = _
  rw [← map_pow]
  apply congrArg Y
  apply Subtype.ext
  exact inclusion_generator phi

theorem line_generator_one (Y : H →* ℂˣ)
    (hY : (Y ⟨generatorElement phi, hg⟩ : ℂ) = 1) :
    (line phi H Y (squareGenerator phi H hg) : ℂ) = 1 := by
  rw [line_generator, Units.val_pow_eq_pow_val, hY, one_pow]

variable [Finite S]

theorem line_coefficient_fixed (Y : H →* ℂˣ)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hY : LinearCharacterGalois.coefficient tau Y = Y) :
    LinearCharacterGalois.coefficient tau (line phi H Y) = line phi H Y := by
  apply MonoidHom.ext
  intro a
  apply Units.ext
  rw [LinearCharacterGalois.coefficient_coe]
  have hc : (LinearCharacterGalois.closure (line phi H Y) a : cyclotomicClosure) =
      (LinearCharacterGalois.closure Y (lowerMap (inclusion phi) H a) : cyclotomicClosure) := by
    apply Subtype.ext
    simp only [LinearCharacterGalois.closure_coe]
    rfl
  rw [hc]
  change (LinearCharacterGalois.coefficient tau Y (lowerMap (inclusion phi) H a) : ℂ) = _
  rw [hY]
  rfl

end Feit.CyclicSquareLowerLineR30
