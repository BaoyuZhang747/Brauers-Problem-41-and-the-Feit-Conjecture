import Feit.OrdinarySplittingInertiaWeights
import Feit.ExtensionReturnHom
import Feit.FiniteCyclicReturnKernel

/-! The actual inverse image of finite prime inertia acts on the same chosen
ordinary extension. If it fixes the restricted character and quotient-order
roots, its literal torsor displacement is a homomorphism to quotient lines.
No return homomorphism or coefficient invariance is supplied as an input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryInertiaReturnHom

open NumberField

private theorem comap_mem {A B : Type*} [Group A] [Group B]
    (H : Subgroup B) (φ : A →* B) (x : H.comap φ) : φ x.val ∈ H := x.property

variable {G : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (θ : Irr N) (X : CharacterExtensions N θ)
  (R : FiniteCyclotomicRealisation X.val.realization)
  (P : Ideal (𝓞 R.field))

/-- All closure automorphisms whose actual finite coefficient restriction is
in the actual prime inertia group. -/
def inertia : Subgroup (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :=
  (P.inertia (R.field ≃ₐ[ℚ] R.field)).comap R.coefficientRestriction

omit [Finite G] [N.Normal] in
theorem inertia_mem (σ : inertia N θ X R P) :
    R.coefficientRestriction σ.val ∈ P.inertia (R.field ≃ₐ[ℚ] R.field) :=
  comap_mem (P.inertia (R.field ≃ₐ[ℚ] R.field)) R.coefficientRestriction σ

omit [N.Normal] in
private theorem field_le_closure : θ.field ≤ cyclotomicClosure := by
  simpa only [Irr.realization_field] using θ.realization.hasCyclotomicConductor.le_closure

variable (hθ : ∀ σ : inertia N θ X R P, FixesFieldInCyclotomicClosure θ.field σ.val)
  (hG : BrauerRealisationInput G)

def toFieldFixer : inertia N θ X R P →* (IntermediateField.restrict (field_le_closure N θ)).fixingSubgroup where
  toFun σ := ⟨σ.val, by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact (fixesFieldInCyclotomicClosure_iff (field_le_closure N θ) σ.val).mp (hθ σ)⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

variable (hroots : ∀ σ : inertia N θ X R P, ∀ z : cyclotomicClosure,
  z ^ Nat.card (G ⧸ N) = 1 → σ.val z = z)

/-- Actual prime inertia displacement, with its homomorphism law proved from
the already checked actual extension cocycle. -/
def hom : inertia N θ X R P →* (G ⧸ N →* ℂˣ) where
  toFun σ := CyclicNormExtensionReturns.returnLine N θ X θ.field
    (field_le_closure N θ) le_rfl hG (toFieldFixer N θ X R P hθ σ)
  map_one' := by
    rw [map_one]
    exact CyclicNormExtensionReturns.returnLine_eq_one_of_fixed N θ X θ.field
      (field_le_closure N θ) le_rfl hG 1 (fun _ _ => rfl)
  map_mul' σ τ := by
    rw [map_mul, CyclicNormExtensionReturns.returnLine_mul]
    apply congrArg (fun z => CyclicNormExtensionReturns.returnLine N θ X θ.field
      (field_le_closure N θ) le_rfl hG (toFieldFixer N θ X R P hθ σ) * z)
    exact ExtensionReturnHom.coefficient_eq_self_of_roots_fixed
      (toFieldFixer N θ X R P hθ σ).val (hroots σ) _

theorem return_eq (σ : inertia N θ X R P) :
    Irr.galoisConjugate hG σ.val X.val =
      X.val.twist ((hom N θ X R P hθ hG hroots σ).comp (QuotientGroup.mk' N)) := by
  exact (congrArg Subtype.val
    (CyclicNormExtensionReturns.returnLine_smul N θ X θ.field
      (field_le_closure N θ) le_rfl hG (toFieldFixer N θ X R P hθ σ))).symm

theorem hom_eq_one_iff (σ : inertia N θ X R P) :
    hom N θ X R P hθ hG hroots σ = 1 ↔ Irr.galoisConjugate hG σ.val X.val = X.val := by
  change CyclicNormExtensionReturns.returnLine N θ X θ.field
    (field_le_closure N θ) le_rfl hG (toFieldFixer N θ X R P hθ σ) = 1 ↔ _
  rw [FiniteCyclicReturnKernel.returnLine_eq_one_iff]
  exact (Irr.galoisConjugate_eq_self_iff hG σ.val X.val).symm

theorem hom_trivial_iff : hom N θ X R P hθ hG hroots = 1 ↔
    ∀ σ : inertia N θ X R P, Irr.galoisConjugate hG σ.val X.val = X.val := by
  constructor
  · intro he σ
    apply (hom_eq_one_iff N θ X R P hθ hG hroots σ).mp
    exact DFunLike.congr_fun he σ
  · intro he
    exact MonoidHom.ext (fun σ => (hom_eq_one_iff N θ X R P hθ hG hroots σ).mpr (he σ))

end Feit.OrdinaryInertiaReturnHom
