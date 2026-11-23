import Feit.VirtualDeterminantChosenExtensions
import Feit.VirtualMultiplicityScalarDeterminant
import Feit.VirtualFiberProductCentralizer

/-!
# Normalized values of the same determinant-corrected extensions

An element killed by the quotient defining beta acts trivially on every
actual inflated summand. If its two fibre coordinates centralize the normal
kernels, the same determinant correction used for the Galois return makes
the two normalized character values equal.
-/

noncomputable section
namespace Feit.VirtualDeterminant
open VirtualFiberProduct

variable {A B E P : Type*} [Group A] [Group B] [Group E] [Group P]
  [Finite A] [Finite B] [Finite E]

theorem correctedUpper_normalized_of_inflation
    (πA : A →* E) (πB : B →* E)
    (surjA : Function.Surjective πA) (surjB : Function.Surjective πB)
    (χ : Irr πA.ker) (θ : Irr πB.ker) (X0 : Irr A) (Y : Irr B)
    (extX : ∀ n : πA.ker, X0 n.val = χ n)
    (extY : ∀ m : πB.ker, Y m.val = θ m)
    (p : Ambient πA πB →* P) (surjp : Function.Surjective p)
    (β : VirtualCharacter P)
    (hdegree : VirtualCharacter.degree
      (multiplicity πA πB surjA surjB χ θ X0 Y extX extY
        (VirtualCharacter.inflate p surjp β)) = 1)
    (d : Ambient πA πB) (hd : p d = 1)
    (hcentralA : d.val.1 ∈ Subgroup.centralizer (πA.ker : Set A))
    (hcentralB : d.val.2 ∈ Subgroup.centralizer (πB.ker : Set B)) :
    correctedUpper πA πB surjA surjB χ θ X0 Y extX extY
        (VirtualCharacter.inflate p surjp β) d.val.1 /
      correctedUpper πA πB surjA surjB χ θ X0 Y extX extY
        (VirtualCharacter.inflate p surjp β) 1 = Y d.val.2 / Y 1 := by
  let RX := X0.realization.representation
  let RY := Y.realization.representation
  let hx := fun n : πA.ker => (congrFun X0.realization_character n.val).trans (extX n)
  let hy := fun m : πB.ker => (congrFun Y.realization_character m.val).trans (extY m)
  let := upper_normal_irreducible πA χ RX hx
  let := lower_normal_irreducible πB θ RY hy
  let R := tensorRepresentation πA πB RX RY
  let N := normal πA πB
  let := tensorRepresentation_normal_irreducible πA πB RX RY
  let e := quotientEquiv πA πB surjA surjB
  let a := centralizerRatio πA πB RX RY ⟨d.val.1, hcentralA⟩ ⟨d.val.2, hcentralB⟩
  have hR : R d = (a : ℂ) • 1 :=
    tensorRepresentation_centralizer_scalar πA πB RX RY d hcentralA hcentralB
  have hdegreeQ : VirtualCharacter.degree
      (VirtualMultiplicity.characterMap N R (VirtualCharacter.inflate p surjp β)) = 1 := by
    change VirtualCharacter.degree (pullbackVirtual e.symm
      (VirtualMultiplicity.characterMap N R (VirtualCharacter.inflate p surjp β))) = 1 at hdegree
    rwa [pullbackVirtual_degree] at hdegree
  have hdetQ := VirtualMultiplicity.determinant_characterMap_inflate_scalar_of_degree_one
    N R p surjp β d hd a hR hdegreeQ
  have he : e.symm (projection πA πB d) = QuotientGroup.mk' N d := by
    apply e.injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hdet : (correction πA πB surjA surjB χ θ X0 Y extX extY
      (VirtualCharacter.inflate p surjp β) (projection πA πB d) : ℂ) = (a : ℂ)⁻¹ := by
    change (VirtualCharacter.determinant (pullbackVirtual e.symm
      (VirtualMultiplicity.characterMap N R (VirtualCharacter.inflate p surjp β)))
      (projection πA πB d) : ℂ) = _
    rw [pullbackVirtual_determinant]
    change (VirtualCharacter.determinant
      (VirtualMultiplicity.characterMap N R (VirtualCharacter.inflate p surjp β))
      (e.symm (projection πA πB d)) : ℂ) = _
    rw [he]
    exact hdetQ
  have hxn : X0 d.val.1 / X0 1 =
      (CentralizerScalar.character πA.ker RX ⟨d.val.1, hcentralA⟩ : ℂ) := by
    have hh := CentralizerScalar.normalized_trace πA.ker RX ⟨d.val.1, hcentralA⟩
    rw [← Representation.char_one RX] at hh
    change X0.realization.character d.val.1 / X0.realization.character 1 = _ at hh
    rwa [X0.realization_character] at hh
  have hyn : Y d.val.2 / Y 1 =
      (CentralizerScalar.character πB.ker RY ⟨d.val.2, hcentralB⟩ : ℂ) := by
    have hh := CentralizerScalar.normalized_trace πB.ker RY ⟨d.val.2, hcentralB⟩
    rw [← Representation.char_one RY] at hh
    change Y.realization.character d.val.2 / Y.realization.character 1 = _ at hh
    rwa [Y.realization_character] at hh
  rw [correctedUpper, Irr.twist_apply, Irr.twist_apply,
    map_one, Units.val_one, one_mul, MonoidHom.comp_apply]
  change (correction πA πB surjA surjB χ θ X0 Y extX extY
    (VirtualCharacter.inflate p surjp β) (projection πA πB d) : ℂ) *
    X0 d.val.1 / X0 1 = Y d.val.2 / Y 1
  rw [mul_div_assoc, hdet, hxn, hyn]
  simp only [a, centralizerRatio, Units.val_div_eq_div_val]
  field_simp [Units.ne_zero]
  exact (div_eq_iff (Units.ne_zero _)).mpr (mul_comm _ _)

end Feit.VirtualDeterminant
