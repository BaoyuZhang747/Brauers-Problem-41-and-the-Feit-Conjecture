import Feit.ExtensionGaloisCocycleAction
import Feit.CharacterExtensionRestriction

/-! The actual coefficient return of a fixed irreducible extension.
Value containment on an intermediate subgroup makes the quotient return
trivial there. This uses irreducible restriction and torsor freeness, not
division by character values, which may vanish. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclicNormExtensionReturns
open CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (θ : Irr N) (X : CharacterExtensions N θ)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure) (hθ : θ.field ≤ K)
    (hA : BrauerRealisationInput A)

def returnLine (σ : (IntermediateField.restrict hK).fixingSubgroup) : A ⧸ N →* ℂˣ :=
  difference N θ (galois N θ hA σ.val
    (ExtensionGaloisCocycleAction.fixes_theta N θ K hK hθ σ) X) X

theorem returnLine_smul (σ : (IntermediateField.restrict hK).fixingSubgroup) :
    returnLine N θ X K hK hθ hA σ • X =
      galois N θ hA σ.val (ExtensionGaloisCocycleAction.fixes_theta N θ K hK hθ σ) X :=
  difference_smul N θ _ X

theorem returnLine_mul (σ τ : (IntermediateField.restrict hK).fixingSubgroup) :
    returnLine N θ X K hK hθ hA (σ * τ) =
      returnLine N θ X K hK hθ hA σ *
        LinearCharacterGalois.coefficient σ.val (returnLine N θ X K hK hθ hA τ) := by
  let : Nonempty (CharacterExtensions N θ) := ⟨X⟩
  let : CommGroup (IntermediateField.restrict hK).fixingSubgroup :=
    { toGroup := inferInstance
      mul_comm σ τ := Subtype.ext
        (@mul_comm' (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) _
          cyclotomicClosure_isAbelianGalois.toIsMulCommutative σ.val τ.val) }
  exact ExtensionGaloisCocycle.displacement_cocycle
    (ExtensionGaloisCocycleAction.lineAction N K hK)
    (ExtensionGaloisCocycleAction.extensionAction N θ K hK hθ hA)
    (by
      intro δ ℓ Y
      exact ExtensionGaloisCocycleAction.compatible N θ K hK hθ hA δ ℓ Y) X σ τ

theorem returnLine_eq_one_of_fixed
    (σ : (IntermediateField.restrict hK).fixingSubgroup)
    (hfix : FixesFieldInCyclotomicClosure X.val.field σ.val) :
    returnLine N θ X K hK hθ hA σ = 1 := by
  have hg : galois N θ hA σ.val
      (ExtensionGaloisCocycleAction.fixes_theta N θ K hK hθ σ) X = X :=
    Subtype.ext ((Irr.galoisConjugate_eq_self_iff hA σ.val X.val).mpr hfix)
  change difference N θ _ X = 1
  rw [hg]
  have h1 : (1 : A ⧸ N →* ℂˣ) • X = X := by
    apply CharacterExtensions.ext
    intro a
    rw [CharacterExtensions.smul_apply]
    simp
  have hd := smul_difference N θ (1 : A ⧸ N →* ℂˣ) X
  rw [h1] at hd
  exact hd

theorem returnLine_trivial_on_subgroup (B : Subgroup A) (hNB : N ≤ B)
    (hvalues : ∀ b : B, X (b : A) ∈ K)
    (σ : (IntermediateField.restrict hK).fixingSubgroup) :
    (returnLine N θ X K hK hθ hA σ).comp (quotientInclusion N B) = 1 := by
  have hg : restriction N θ B hNB
      (galois N θ hA σ.val (ExtensionGaloisCocycleAction.fixes_theta N θ K hK hθ σ) X) =
      restriction N θ B hNB X := by
    apply CharacterExtensions.ext
    intro b
    rw [restriction_apply, CharacterExtensions.galois_apply, restriction_apply]
    have hfix := (IntermediateField.mem_fixingSubgroup_iff _ σ.val).mp σ.property
      (X.val.closureValue (b : A))
      ((IntermediateField.mem_restrict hK _).mpr (by simpa using hvalues b))
    exact (congrArg (fun z : cyclotomicClosure => (z : ℂ)) hfix).trans
      (Irr.closureValue_coe X.val (b : A))
  have hd := restriction_difference N θ B hNB
    (galois N θ hA σ.val (ExtensionGaloisCocycleAction.fixes_theta N θ K hK hθ σ) X) X
  rw [hg] at hd
  have h1 : difference (N.subgroupOf B) (normalCharacter N θ B hNB)
      (restriction N θ B hNB X) (restriction N θ B hNB X) = 1 := by
    have he : (1 : B ⧸ N.subgroupOf B →* ℂˣ) • restriction N θ B hNB X =
        restriction N θ B hNB X := by
      apply CharacterExtensions.ext
      intro b
      rw [CharacterExtensions.smul_apply]
      simp
    have hdiff := smul_difference (N.subgroupOf B)
      (normalCharacter N θ B hNB) 1 (restriction N θ B hNB X)
    rw [he] at hdiff
    exact hdiff
  rw [h1] at hd
  exact hd.symm

/-- Source restriction to N<phi^F> forces the actual return on phi to
be an F-th root of unity, including the possibility F=1. -/
theorem returnLine_generator_pow (B : Subgroup A) (hNB : N ≤ B)
    (hvalues : ∀ b : B, X (b : A) ∈ K) (g : A) (F : ℕ) (hg : g ^ F ∈ B)
    (σ : (IntermediateField.restrict hK).fixingSubgroup) :
    returnLine N θ X K hK hθ hA σ (QuotientGroup.mk' N g) ^ F = 1 := by
  have he := DFunLike.congr_fun
    (returnLine_trivial_on_subgroup N θ X K hK hθ hA B hNB hvalues σ)
    (QuotientGroup.mk' (N.subgroupOf B) ⟨g ^ F, hg⟩)
  change returnLine N θ X K hK hθ hA σ (QuotientGroup.mk' N (g ^ F)) = 1 at he
  simpa only [map_pow] using he

end Feit.CyclicNormExtensionReturns
