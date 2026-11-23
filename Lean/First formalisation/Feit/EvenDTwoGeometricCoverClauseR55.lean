import Feit.EvenDOriginalTwoGeometricLeviR48
import Feit.EvenDGraphGeometricCoverClauseR55

/-! The original toral/A1 mixed-actor branch on the same actual cover. Both
raw quotient sources are constructed on the same chi, Levi and induction
operator; the retained theorem constructs and aligns their virtuals and
performs 3-minus-2. No branch, virtual, selected beta or matched output is
an input. Actual geometry, source population and outer-index identification
remain INTERNAL application obligations. This is split-D graph triality. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDTwoGeometricCoverClauseR55
open EvenDOriginalBranchEmbeddingR46 EvenDOriginalCommonOrdinaryR47
open VirtualDiagonalCentralizer CoprimeMultiplicitySourceGeometryR2

variable {S : Type} [Group S] [Finite S] (chi : Irr S)
  (H : Subgroup (fullAmbient chi)) (M : Subgroup S)
  (hM : H.comap (inner chi)=M) (hcentre : Subgroup.center S=⊥)
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
  (E : Set (Irr M)) (s : ℕ)
  (G2 G3 : EvenDOriginalQuotientSourceR48.Source chi H M R E s)




/-- Construct the exact common-fibre result before transporting the same
ordinary character and restricting to the full preimage of the chosen B. -/
theorem prescribed_cover_clause
    (hindex2 : (Subgroup.map (quotientProjection (fullNormal chi)) G2.lower).index=3) (hindex3 : (Subgroup.map (quotientProjection (fullNormal chi)) G3.lower).index=2)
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
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (rho : OrdinaryIrreducibleCharacter cover.Carrier) (e : S ≃* cover.Carrier)
    (htrace : ∀ x, chi x = rho.character (e x))
    (B : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (_hnil : Group.IsNilpotent B)
    (hB : B ≤ rho.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho
      (B.comap (outerAutomorphismMap cover.Carrier))) := by
  obtain ⟨beta, hbeta, hsigned, P, em, hcoord, hlower, hfield⟩ :=
    EvenDOriginalTwoGeometricLeviR48.original_two_geometric_sources_Levi_full_stabilizer
      chi H M hM hcentre R E s G2 G3 hindex2 hindex3 hproper hUnique hStable
      hCovariance hGalois hBrauer
  have ht : ∀ x, chi.realization.character x = rho.character (e x) := by
    simpa only [Irr.realization_character] using htrace
  have hs : fullAmbient chi = chi.realization.automorphismStabilizer :=
    SourceConstituentConclusionAssemblyR6.automorphisms_eq_realization_stabilizer chi
  have ha : (fullAmbient chi).map (MulAut.congr e).toMonoidHom =
      rho.automorphismStabilizer := by
    rw [hs]
    exact TypeASourceTransportR43.stabilizer_map_of_trace rho e ht
  let P0 := TypeASourceTransportR43.onEquiv P rho e ht _ ha
  exact ⟨TypeASourceTransportR43.restrictAction P0
    (B.comap (outerAutomorphismMap cover.Carrier))
    ((rho.outer_subgroup_le_stabilizer_image_iff B).mp hB)
    (TypeASourceTransportR43.inner_mem_outer_preimage B)⟩

end Feit.EvenDTwoGeometricCoverClauseR55
