import Feit.CyclicTorsorLocalGlobal
import Feit.CanonicalCyclicExtension
import Feit.CyclotomicKummerCocycle

/-!
# Actual character extensions with Kummer returns

This supplies the character-theoretic assembly for `exc:local-global-extension`.
The pointwise return hypothesis is explicit: deriving it from local completions
by Chebotarev, and the decomposition-group alternative at two, remain separate
arithmetic obligations. No completion or local hypothesis is silently replaced
by this intermediate theorem.
-/

noncomputable section
namespace Feit.LocalGlobalCharacterReturns

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (θ : Irr N)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure) (hθ : θ.field ≤ K)
  (g : A ⧸ N) (hg : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers g)
  (t : cyclotomicClosureˣ)
  (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)

include hθ

/-- One actual extension realizes all prescribed Kummer returns. Local
solutions may depend on sigma; the constructed extension does not. -/
theorem exists_of_pointwise
    (h : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ n : N, θ (conjugationAction N a n) = θ n)
    (hloc : ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
      ∃ X : CharacterExtensions N θ,
        Irr.galoisConjugate h σ.val X.val = X.val.twist
          ((CyclotomicKummerCocycle.line hg K hK t ht σ).comp (QuotientGroup.mk' N)))
    (hcyc : IsCyclic ((ZMod.unitsMap (Nat.ordProj_dvd (Nat.card (A ⧸ N)) 2)).comp
      (CyclotomicPrimaryAction.action (IntermediateField.restrict hK)
        (CanonicalCyclicExtension.primitiveRoot_isPrimitive (Nat.card (A ⧸ N))))).range) :
    ∃ X : CharacterExtensions N θ,
      ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
        Irr.galoisConjugate h σ.val X.val = X.val.twist
          ((CyclotomicKummerCocycle.line hg K hK t ht σ).comp (QuotientGroup.mk' N)) := by
  let : Nonempty (CharacterExtensions N θ) :=
    CyclicIrreducibleExtension.nonempty_characterExtensions N θ hinv
  let : CommGroup (A ⧸ N) := IsCyclic.commGroup
  let : CommGroup (IntermediateField.restrict hK).fixingSubgroup :=
    { toGroup := inferInstance
      mul_comm σ τ := Subtype.ext
        (@mul_comm' (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) _
          cyclotomicClosure_isAbelianGalois.toIsMulCommutative σ.val τ.val) }
  have hζ := CanonicalCyclicExtension.primitiveRoot_isPrimitive (Nat.card (A ⧸ N))
  obtain ⟨X, hX⟩ := ExtensionGaloisCocycle.exists_prescribed_returns_any_group
    (ExtensionGaloisCocycleAction.lineAction N K hK)
    (ExtensionGaloisCocycleAction.extensionAction N θ K hK hθ h)
    CyclicLineCoordinates.coordinates
    (CyclotomicPrimaryAction.action (IntermediateField.restrict hK) hζ)
    (by
      intro σ ℓ X
      exact ExtensionGaloisCocycleAction.compatible N θ K hK hθ h σ ℓ X)
    (by
      intro σ ℓ
      change (CyclicLineCoordinates.coordinates
        (LinearCharacterGalois.coefficient σ.val ℓ)).toAdd =
        (hζ.autToPow ℚ σ.val : ZMod (Nat.card (A ⧸ N))) *
          (CyclicLineCoordinates.coordinates ℓ).toAdd
      exact CyclicLineCoordinates.coordinates_coefficient hζ σ.val ℓ)
    (CyclotomicKummerCocycle.line hg K hK t ht)
    (CyclotomicKummerCocycle.line_mul hg K hK t ht)
    (fun σ => by
      obtain ⟨Y, hY⟩ := hloc σ
      exact ⟨Y, Subtype.ext hY⟩) hcyc
  refine ⟨X, fun σ => ?_⟩
  exact congrArg Subtype.val (hX σ)

end Feit.LocalGlobalCharacterReturns
