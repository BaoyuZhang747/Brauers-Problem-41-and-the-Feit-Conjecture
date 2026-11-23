import Feit.ExtensionReturnHom
import Feit.FiniteCyclicReturnKernel
import Feit.RelativeGaloisDegree

/-!
# Actual return kernels and relative character-field degrees

The relative degree of K Q(X) over K is identified with the index of the
actual character-fixing subgroup, without any assumption about roots being
fixed. When all quotient-order roots are fixed, the actual return cocycle
is a homomorphism and its image cardinality is exactly that degree.

The resulting divisibility theorem applies to that root-fixed case. It is
not asserted to prove the affine 2/3-primary orbit argument in
`two_prime_extensions.tex`, lines 128--140, where K need not contain all
quotient-order roots.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ExtensionReturnFieldDegree

variable {A : Type*} [Group A] [Finite A]

theorem character_field_le_closure (χ : Irr A) : χ.field ≤ cyclotomicClosure := by
  simpa only [Irr.realization_field] using χ.realization.hasCyclotomicConductor.le_closure

def characterFieldInClosure (χ : Irr A) : IntermediateField ℚ cyclotomicClosure :=
  IntermediateField.restrict (character_field_le_closure χ)

@[simp] theorem characterFieldInClosure_lift (χ : Irr A) :
    IntermediateField.lift (characterFieldInClosure χ) = χ.field :=
  IntermediateField.lift_restrict (character_field_le_closure χ)

theorem mem_characterFieldInClosure_fixing (χ : Irr A)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    σ ∈ (characterFieldInClosure χ).fixingSubgroup ↔
      FixesFieldInCyclotomicClosure χ.field σ := by
  rw [IntermediateField.mem_fixingSubgroup_iff,
    fixesFieldInCyclotomicClosure_iff (character_field_le_closure χ)]
  rfl

/-- This is the actual degree [K Q(χ):K], not an absolute degree bound.
No root-fixing or return-homomorphism hypothesis occurs here. -/
theorem relative_degree_eq_character_fixing_index (χ : Irr A)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure) :
    K.relfinrank (K ⊔ χ.field) =
      ((characterFieldInClosure χ).fixingSubgroup.subgroupOf
        (IntermediateField.restrict hK).fixingSubgroup).index := by
  let Kc := IntermediateField.restrict hK
  let Lc := Kc ⊔ characterFieldInClosure χ
  have hdegree : Kc.relfinrank Lc = K.relfinrank (K ⊔ χ.field) := by
    rw [← IntermediateField.relfinrank_map_map Kc Lc cyclotomicClosure.val]
    change (IntermediateField.lift Kc).relfinrank (IntermediateField.lift Lc) = _
    simp only [Lc, IntermediateField.lift_sup, Kc,
      IntermediateField.lift_restrict, characterFieldInClosure_lift]
  have hsub : (Lc.fixingSubgroup.subgroupOf Kc.fixingSubgroup) =
      (characterFieldInClosure χ).fixingSubgroup.subgroupOf Kc.fixingSubgroup := by
    ext σ
    simp only [Subgroup.mem_subgroupOf, Lc, IntermediateField.fixingSubgroup_sup,
      Subgroup.mem_inf, σ.property, true_and]
  exact hdegree.symm.trans
    ((RelativeGaloisDegree.relative_degree_eq_index Kc Lc le_sup_left).trans
      (congrArg Subgroup.index hsub))

variable (N : Subgroup A) [N.Normal] (θ : Irr N) (X : CharacterExtensions N θ)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure) (hθ : θ.field ≤ K)
    (hA : BrauerRealisationInput A)

/-- The kernel of the actual return homomorphism on an arbitrary root-fixed
subgroup is exactly its intersection with the actual character-field fixer. -/
theorem hom_kernel
    (Δ : Subgroup (IntermediateField.restrict hK).fixingSubgroup)
    (hroots : ∀ σ : Δ, ∀ z : cyclotomicClosure,
      z ^ Nat.card (A ⧸ N) = 1 → σ.val.val z = z) :
    (ExtensionReturnHom.hom N θ X K hK hθ hA Δ hroots).ker =
      (characterFieldInClosure X.val).fixingSubgroup.comap
        ((IntermediateField.restrict hK).fixingSubgroup.subtype.comp Δ.subtype) := by
  ext σ
  change CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA σ.val = 1 ↔
    σ.val.val ∈ (characterFieldInClosure X.val).fixingSubgroup
  rw [FiniteCyclicReturnKernel.returnLine_eq_one_iff,
    mem_characterFieldInClosure_fixing]

/-- Actual returns of the entire group fixing K, when that group fixes the
quotient-order roots. No finite group of arbitrarily chosen lifts is used. -/
def fullHom (hroots : ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
    ∀ z : cyclotomicClosure, z ^ Nat.card (A ⧸ N) = 1 → σ.val z = z) :
    (IntermediateField.restrict hK).fixingSubgroup →* (A ⧸ N →* ℂˣ) :=
  (ExtensionReturnHom.hom N θ X K hK hθ hA ⊤ (fun σ => hroots σ.val)).comp
    Subgroup.topEquiv.symm.toMonoidHom

@[simp] theorem fullHom_apply
    (hroots : ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
      ∀ z : cyclotomicClosure, z ^ Nat.card (A ⧸ N) = 1 → σ.val z = z)
    (σ : (IntermediateField.restrict hK).fixingSubgroup) :
    fullHom N θ X K hK hθ hA hroots σ =
      CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA σ := rfl

theorem fullHom_kernel
    (hroots : ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
      ∀ z : cyclotomicClosure, z ^ Nat.card (A ⧸ N) = 1 → σ.val z = z) :
    (fullHom N θ X K hK hθ hA hroots).ker =
      (characterFieldInClosure X.val).fixingSubgroup.subgroupOf
        (IntermediateField.restrict hK).fixingSubgroup := by
  ext σ
  change CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA σ = 1 ↔
    σ.val ∈ (characterFieldInClosure X.val).fixingSubgroup
  rw [FiniteCyclicReturnKernel.returnLine_eq_one_iff,
    mem_characterFieldInClosure_fixing]

theorem relative_degree_eq_image_card
    (hroots : ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
      ∀ z : cyclotomicClosure, z ^ Nat.card (A ⧸ N) = 1 → σ.val z = z) :
    K.relfinrank (K ⊔ X.val.field) =
      Nat.card (fullHom N θ X K hK hθ hA hroots).range := by
  rw [relative_degree_eq_character_fixing_index X.val K hK,
    ← fullHom_kernel N θ X K hK hθ hA hroots, Subgroup.index_ker]

include hθ hA in
/-- Divisibility is derived from the actual return image and Galois
correspondence. The quotient-order root-fixing assumption is explicit. -/
theorem relative_degree_dvd_quotient_card [IsCyclic (A ⧸ N)]
    (hroots : ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
      ∀ z : cyclotomicClosure, z ^ Nat.card (A ⧸ N) = 1 → σ.val z = z) :
    K.relfinrank (K ⊔ X.val.field) ∣ Nat.card (A ⧸ N) := by
  rw [relative_degree_eq_image_card N θ X K hK hθ hA hroots,
    ← ExtensionReturnHom.lineGroup_card (E := A ⧸ N)]
  exact Subgroup.card_subgroup_dvd_card _

end Feit.ExtensionReturnFieldDegree
