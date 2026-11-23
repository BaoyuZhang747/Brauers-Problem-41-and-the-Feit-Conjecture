import Feit.EvenDOriginalCommonMatchedR47
import Feit.ConjugationImageTransport
import Feit.MatchedRealizationOriginalCoordinatesR2

/-! Return the actual common-fibre construction to the original S, chi,
Levi series and full character stabilizer Aut(S)_chi. The entire action-image
identity is derived from the original normal embedding, not supplied.
Both Branch records are intermediate constructed outputs: their raw producer
applications remain in the callers and are not relabelled as background. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalFullStabilizerReturnR48
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct VirtualDiagonalCentralizer
open EvenDOriginalCommonBranchR46 EvenDOriginalCommonOrdinaryR47
open CoprimeMultiplicitySourceGeometryR2 CocycleCoverGeometryR2

section Action
variable {S : Type} [Group S] (chi : Irr S) (hcentre : Subgroup.center S=⊥)

/-- Literal conjugation in the full original stabilizer recovers ALL of it. -/
theorem original_full_action_image :
    (conjugationImage (fullNormal chi)).map
      (MulAut.congr (EvenDOriginalCommonNormalR46.normalEquiv chi hcentre).symm).toMonoidHom=
      fullAmbient chi := by
  apply conjugationImage_map_congr_of_surjective (fullNormal chi)
    (EvenDOriginalCommonNormalR46.normalEquiv chi hcentre).symm (fullAmbient chi)
    (MonoidHom.id _) (fun x => ⟨x,rfl⟩)
  intro f n
  obtain ⟨x,rfl⟩ := (EvenDOriginalCommonNormalR46.normalEquiv chi hcentre).surjective n
  rw [EvenDOriginalCommonNormalR46.normal_conjugation,
    MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
  rfl

end Action

variable {S : Type} [Group S] [Finite S] (chi : Irr S)
  (H : Subgroup (fullAmbient chi)) (M : Subgroup S)
  (hM : H.comap (inner chi)=M) (hcentre : Subgroup.center S=⊥)
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
  (E : Set (Irr M)) (s : ℕ)
  {B2 B3 : Type} [Group B2] [Group B3] [Finite B2] [Finite B3]
  (P2 : Branch chi H M R E s B2) (P3 : Branch chi H M R E s B3)

local notation "N" => fullNormal chi
local notation "L2" => lower chi H M R E s P2
local notation "L3" => lower chi H M R E s P3
local notation "A2" => Subgroup.map (quotientProjection N) L2
local notation "A3" => Subgroup.map (quotientProjection N) L3
local notation "RN" => EvenDOriginalCommonSeriesR46.operator chi H M hM hcentre R
local notation "EN" => EvenDOriginalCommonSeriesR46.series chi H M hM hcentre E
local notation "chiN" => EvenDOriginalCommonNormalR46.upper chi hcentre

theorem original_two_branch_full_stabilizer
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
        P.pair.alpha.field=beta.field := by
  obtain ⟨theta,ht,hs,P,hfield⟩ :=
    EvenDOriginalCommonMatchedR47.original_two_branch_matched chi H M hM hcentre R E s
      P2 P3 hindex2 hindex3 hproper hUnique hStable hCovariance hGalois hBrauer
  obtain ⟨beta,hbeta,rfl⟩ := ht
  let eN := EvenDOriginalCommonNormalR46.normalEquiv chi hcentre
  let eM := EvenDOriginalCommonLowerR46.lowerEquiv chi H M hM hcentre
  have hcl : (fun m => (pullbackIrr eM.symm beta).closureValue (eM m))=beta.closureValue := by
    funext m
    rw [CentralInflationTransportR34.pullback_closureValue,MulEquiv.symm_apply_apply]
  have hsOriginal (g : S) : chi g=((-1 : cyclotomicClosure)^s * R beta.closureValue g : ℂ) := by
    have hg := hs (eN g)
    rw [EvenDOriginalCommonNormalR46.upper,pullbackIrr_apply] at hg
    change chi (eN.symm (eN g))=((-1 : cyclotomicClosure)^s *
      R (fun m => (pullbackIrr eM.symm beta).closureValue (eM m)) (eN.symm (eN g)) : ℂ) at hg
    simpa only [MulEquiv.symm_apply_apply,hcl] using hg
  have htrace : ∀ n, (chiN).realization.character n=chi.realization.character (eN.symm n) := by
    intro n
    simp only [eN,Irr.realization_character,EvenDOriginalCommonNormalR46.upper,pullbackIrr_apply]
  let P0 := P.originalCoordinates eN.symm chi.realization (fullAmbient chi)
    htrace (original_full_action_image chi hcentre)
  refine ⟨beta,hbeta,hsOriginal,P0,?_⟩
  change P.pair.alpha.field=beta.field
  exact hfield.trans (VirtualCentralizer.pullbackIrr_field _ beta)

end Feit.EvenDOriginalFullStabilizerReturnR48
