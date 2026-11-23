import Feit.PrimitiveNormalBaseReturn
import Feit.LadischSubgroupReturn

/-!+# Returning the component-pair branch to the original finite group

Apply the actual normal-base construction to the prescribed replacement
character, then transport its constructed subgroup and character through
the published Ladisch correspondence. No existence of a suitable returned
subgroup, lower character, or field inclusion is assumed.
-/

noncomputable section
namespace Feit.PrimitiveOriginalReturn

open NormalInductionCriterion

variable {G K Ω : Type} [Group G] [Finite G] [Group K] [Fintype K]
  [Group Ω] [Finite Ω]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  (V Z : Subgroup K) [V.Normal] [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : LadischReplacement.Data Z₀ η₀ Z η)
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c)

include D P hc in
/-- The component-pair branch yields a proper subgroup of the original
group, with its exact matched index and an ordinary character whose field
contains that of the original prescribed character. The homogeneous
multiplicity remains arbitrary throughout the construction. -/
theorem field_descent
    (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set K)) (hcover : V ⊔ Z = ⊤)
    (hBrauer : BrauerRealisationInput V)
    (ξ : OrdinaryIrreducibleCharacter V) (v : ℕ)
    (homogeneous : ∀ n : N', ξ.character (n : V) = (v : ℂ) * theta.character (e n))
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup K))
    (hcentral : ∀ k : (V ⊓ Z : Subgroup K),
      Subgroup.inclusion inf_le_left k ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left))), f ≠ 0)
    (hinertia : ∀ x : K, (∀ k : (V ⊓ Z : Subgroup K),
      ν.character (normalConjugation (V ⊓ Z) x k) = ν.character k) → x ∈ V)
    (Ξ : OrdinaryIrreducibleCharacter K)
    (hΞ : Ξ.character = inducedCharacterFunction V ξ.character)
    (hη : η.character = inducedCharacterFunction (V.subgroupOf Z)
      (fun k => ν.character (MackeyConsequences.intersectionEquiv V Z k)))
    (χ : OrdinaryIrreducibleCharacter G) (hχΞ : χ.field = Ξ.field) :
    0 < v ∧ ∃ J : Subgroup G, J < ⊤ ∧ J.index = (N ⊓ H).relIndex N ∧
      ∃ ψ : OrdinaryIrreducibleCharacter J, χ.field ≤ ψ.field := by
  obtain ⟨hv, hZD, hproper, hindex, Ψ, hΨ, _, hfields⟩ :=
    PrimitiveNormalBaseReturn.exists_returned_for_eta V Z P e c hc hZ hcover hBrauer
      ξ v homogeneous ν hcentral hAbove hinertia Ξ hΞ η hη
  obtain ⟨J, hJ, hJi, ψ, hψ⟩ := D.return_field_descent
    (PrimitiveNormalBaseReturn.returnedSubgroup V Z P c) χ Ξ hχΞ hZD hproper Ψ hΨ hfields
  exact ⟨hv, J, hJ, hJi.trans hindex, ψ, hψ⟩

end Feit.PrimitiveOriginalReturn
