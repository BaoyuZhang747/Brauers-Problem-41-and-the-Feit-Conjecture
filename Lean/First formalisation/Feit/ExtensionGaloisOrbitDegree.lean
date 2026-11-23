import Feit.ExtensionReturnFieldDegree
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Relative character-field degree and the actual coefficient orbit

The degree [K Q(X):K] is exactly the cardinality of the literal coefficient
orbit of X under all closure automorphisms fixing K. The coefficient action
is the previously proved action on actual character functions. No fixed-root,
orbit-size, or affine-image premise is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ExtensionGaloisOrbitDegree

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (θ : Irr N) (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (hθ : θ.field ≤ K) (hA : BrauerRealisationInput A)

/-- Choosing the specified extension as origin identifies the actual
extension fibre with actual quotient lines. -/
def lineEquiv (X : CharacterExtensions N θ) :
    CharacterExtensions N θ ≃ (A ⧸ N →* ℂˣ) where
  toFun Y := CharacterExtensions.difference N θ Y X
  invFun ℓ := ℓ • X
  left_inv Y := CharacterExtensions.difference_smul N θ Y X
  right_inv ℓ := CharacterExtensions.smul_difference N θ ℓ X

theorem fibre_finite [IsCyclic (A ⧸ N)] (X : CharacterExtensions N θ) :
    Finite (CharacterExtensions N θ) := by
  let : Finite (A ⧸ N →* ℂˣ) := ExtensionReturnHom.lineGroup_finite
  exact Finite.of_injective (lineEquiv N θ X) (lineEquiv N θ X).injective

theorem fibre_card [IsCyclic (A ⧸ N)] (X : CharacterExtensions N θ) :
    Nat.card (CharacterExtensions N θ) = Nat.card (A ⧸ N) :=
  (Nat.card_congr (lineEquiv N θ X)).trans ExtensionReturnHom.lineGroup_card

/-- The action in line coordinates is the literal affine action: actual
coefficient action followed by the actual return line of the origin. -/
theorem lineEquiv_galois (X Y : CharacterExtensions N θ)
    (σ : (IntermediateField.restrict hK).fixingSubgroup) :
    lineEquiv N θ X (CharacterExtensions.galois N θ hA σ.val
      (ExtensionGaloisCocycleAction.fixes_theta N θ K hK hθ σ) Y) =
      LinearCharacterGalois.coefficient σ.val (lineEquiv N θ X Y) *
        CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA σ := by
  have hY := CharacterExtensions.difference_smul N θ Y X
  change CharacterExtensions.difference N θ _ X = _
  rw [← hY, CharacterExtensions.galois_smul,
    ← CyclicNormExtensionReturns.returnLine_smul N θ X K hK hθ hA σ,
    ← mul_smul, CharacterExtensions.smul_difference]
  rw [hY]
  rfl

abbrev action : MulAction (IntermediateField.restrict hK).fixingSubgroup
    (CharacterExtensions N θ) :=
  MulAction.compHom (CharacterExtensions N θ)
    (ExtensionGaloisCocycleAction.extensionAction N θ K hK hθ hA)

/-- The literal set of coefficient conjugates of the specified extension. -/
def orbit (X : CharacterExtensions N θ) : Set (CharacterExtensions N θ) :=
  Set.range (fun σ : (IntermediateField.restrict hK).fixingSubgroup =>
    CharacterExtensions.galois N θ hA σ.val
      (ExtensionGaloisCocycleAction.fixes_theta N θ K hK hθ σ) X)

theorem orbit_eq_actionOrbit (X : CharacterExtensions N θ) :
    letI := action N θ K hK hθ hA
    orbit N θ K hK hθ hA X =
      MulAction.orbit (IntermediateField.restrict hK).fixingSubgroup X := by
  let := action N θ K hK hθ hA
  ext Y
  rfl

theorem stabilizer_eq_field_fixer (X : CharacterExtensions N θ) :
    letI := action N θ K hK hθ hA
    MulAction.stabilizer (IntermediateField.restrict hK).fixingSubgroup X =
      (ExtensionReturnFieldDegree.characterFieldInClosure X.val).fixingSubgroup.subgroupOf
        (IntermediateField.restrict hK).fixingSubgroup := by
  let := action N θ K hK hθ hA
  ext σ
  change CharacterExtensions.galois N θ hA σ.val
      (ExtensionGaloisCocycleAction.fixes_theta N θ K hK hθ σ) X = X ↔
    σ.val ∈ (ExtensionReturnFieldDegree.characterFieldInClosure X.val).fixingSubgroup
  rw [ExtensionReturnFieldDegree.mem_characterFieldInClosure_fixing]
  constructor
  · intro he
    exact (Irr.galoisConjugate_eq_self_iff hA σ.val X.val).mp (congrArg Subtype.val he)
  · intro he
    exact Subtype.ext ((Irr.galoisConjugate_eq_self_iff hA σ.val X.val).mpr he)

theorem relative_degree_eq_orbit_card (X : CharacterExtensions N θ) :
    K.relfinrank (K ⊔ X.val.field) = Nat.card (orbit N θ K hK hθ hA X) := by
  let := action N θ K hK hθ hA
  rw [ExtensionReturnFieldDegree.relative_degree_eq_character_fixing_index X.val K hK,
    ← stabilizer_eq_field_fixer N θ K hK hθ hA X,
    orbit_eq_actionOrbit N θ K hK hθ hA X]
  exact (Nat.card_congr
    (MulAction.orbitEquivQuotientStabilizer
      (IntermediateField.restrict hK).fixingSubgroup X)).symm

end Feit.ExtensionGaloisOrbitDegree
