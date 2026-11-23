import Feit.EvenDOriginalQuotientSourceR48
import Feit.EvenDOriginalCommonLeviR48

/-! Original Case3 toral/A1 conclusion from BOTH raw geometric sources.
The one-graph and triality sources invoke their actual quotient producers,
construct their virtuals internally, transport to the same original Levi,
and feed the checked 3 minus 2 construction. All field, selected-character
exact Levi intersection, literal lower trace and full-stabilizer conclusions refer to the original S and chi. Precise
ordinary-series, geometric realization and quotient-index inputs remain;
no preconstructed Branch, virtual, pairing or matched output is assumed. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalTwoGeometricLeviR48
open EvenDOriginalBranchEmbeddingR46 EvenDOriginalCommonOrdinaryR47
open VirtualDiagonalCentralizer CoprimeMultiplicitySourceGeometryR2

variable {S : Type} [Group S] [Finite S] (chi : Irr S)
  (H : Subgroup (fullAmbient chi)) (M : Subgroup S)
  (hM : H.comap (inner chi)=M) (hcentre : Subgroup.center S=⊥)
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
  (E : Set (Irr M)) (s : ℕ)
  (G2 G3 : EvenDOriginalQuotientSourceR48.Source chi H M R E s)

local notation "A2" => Subgroup.map (quotientProjection (fullNormal chi)) G2.lower
local notation "A3" => Subgroup.map (quotientProjection (fullNormal chi)) G3.lower

theorem original_two_geometric_sources_Levi_full_stabilizer
    (hindex2 : (A2).index=3) (hindex3 : (A3).index=2)
    (hproper : M ≠ ⊤)
    (hUnique : ∃! beta : Irr M, beta ∈ E ∧
      ∀ g, chi g=((-1 : cyclotomicClosure)^s * R beta.closureValue g : ℂ))
    (hStable : ∀ h : H, ∀ beta : Irr M, beta ∈ E →
      Irr.domainConjugate (lowerAction chi H M hM hcentre h) beta ∈ E)
    (hCovariance : ∀ h : H, ∀ beta : Irr M, beta ∈ E → ∀ g : S,
      R (Irr.domainConjugate (lowerAction chi H M hM hcentre h) beta).closureValue g=
        R beta.closureValue (h.val.val g))
    (hGalois : ∀ beta : Irr M, beta ∈ E →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (g : S),
        R (fun m => tau (beta.closureValue m)) g=tau (R beta.closureValue g))
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ beta : Irr M, beta ∈ E ∧
      (∀ g, chi g=((-1 : cyclotomicClosure)^s * R beta.closureValue g : ℂ)) ∧
      ∃ P : CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi),
        ∃ f : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(f m).val,(f m).property.1⟩=(m : S)) ∧
          (∀ m, P.pair.alpha.character (f m)=beta.realization.character m) ∧
          P.pair.alpha.field=beta.field := by
  obtain ⟨P2,hP2⟩ := G2.exists_branch
  obtain ⟨P3,hP3⟩ := G3.exists_branch
  have h2 : (Subgroup.map (quotientProjection (fullNormal chi))
      (EvenDOriginalCommonBranchR46.lower chi H M R E s P2)).index=3 := by
    rw [hP2]
    exact hindex2
  have h3 : (Subgroup.map (quotientProjection (fullNormal chi))
      (EvenDOriginalCommonBranchR46.lower chi H M R E s P3)).index=2 := by
    rw [hP3]
    exact hindex3
  exact EvenDOriginalCommonLeviR48.original_two_branch_Levi_full_stabilizer
    chi H M hM hcentre R E s P2 P3 h2 h3 hproper hUnique hStable hCovariance hGalois hBrauer

end Feit.EvenDOriginalTwoGeometricLeviR48
