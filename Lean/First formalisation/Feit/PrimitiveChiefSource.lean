import Feit.ChiefFactorSource
import Feit.PrimitiveActionSource

/-! Apply the actual composition-factor source alternative to the selected
chief simple factor and the original ambient conjugation image. -/

noncomputable section
namespace Feit.SolvableResidualChiefFactor.Data

variable {G V Q : Type} [Group G] [Finite G] [Group V] [Finite V]
  [Group Q] [Group.IsNilpotent Q]
  (D : SolvableResidualChiefFactor.Data G)
  (N : Subgroup V) [N.Normal] [Group.IsPerfect N]
  (C : Subgroup V) [(N ⊔ C).Normal]
  (hC : C ≤ Subgroup.centralizer (N : Set V))
  (equiv : (V ⧸ (N ⊔ C)) ≃* Q)
  (e : N ⧸ Subgroup.center N ≃* (Fin D.power.d → D.simpleFactor.Carrier))
  (θ : OrdinaryIrreducibleCharacter N)
  (hθ : ∀ v : V, ∀ n : N, θ.character (conjugationAction N v n) = θ.character n)
  (hfaithful : Function.Injective θ.centralCharacter)

local notation "i₀" => (Fin.mk 0 D.positive : Fin D.power.d)
local notation "p" => ComponentMatchedAssembly.quotientPermutation D.simpleFactor.nonabelian
  (ComponentMatchedAssembly.centerQuotientProjection e)
  (ComponentMatchedAssembly.centerQuotientProjection_central e)
  (conjugationImage N) (ComponentMatchedAssembly.centerQuotientProjection_surjective e)

include hC equiv hθ hfaithful in
/-- The source branch supplies a cover for the actual chief simple factor;
the component construction then produces the matched pair for the prescribed
N, theta and ambient action. No matched-pair existence is assumed in the
composition-factor hypothesis. -/
theorem matchedPair_of_compositionFactorSources
    (hsource : CompositionFactorSources G)
    (htrans : ∀ i, ∃ v : V, p ((conjugationAction N).rangeRestrict v) i₀ = i) :
    Nonempty (CyclotomicMatchedPairRealization N θ (conjugationImage N)) := by
  obtain ⟨T, hT⟩ := D.source_of_compositionFactorSources hsource
  exact PrimitiveActionSource.exists_matchedPair N C hC equiv T.cover
    D.simpleFactor.nonabelian e θ hθ hfaithful i₀ htrans hT

include hC equiv hθ hfaithful in
/-- The actual local branch selection for the chief factor. Its left side
retains the precise BKNT certificate; the right side is a constructed matched
pair, not the primitive-descent conclusion. -/
theorem bknt_or_matchedPair
    (hbranches : CompositionFactorBranchInputs G)
    (htrans : ∀ i, ∃ v : V, p ((conjugationAction N).rangeRestrict v) i₀ = i) :
    BKNT.Theorem43Input D.simpleFactor.Carrier ∨
      Nonempty (CyclotomicMatchedPairRealization N θ (conjugationImage N)) := by
  rcases D.branch_of_compositionFactorInputs hbranches with h | h
  · exact Or.inl h
  · obtain ⟨T, hT⟩ := h
    exact Or.inr (PrimitiveActionSource.exists_matchedPair N C hC equiv T.cover
      D.simpleFactor.nonabelian e θ hθ hfaithful i₀ htrans hT)

end Feit.SolvableResidualChiefFactor.Data
