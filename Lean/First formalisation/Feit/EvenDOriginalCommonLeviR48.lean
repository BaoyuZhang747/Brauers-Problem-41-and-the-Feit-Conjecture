import Feit.EvenDOriginalFullStabilizerReturnR48
import Feit.CommonVirtualOriginalIntersectionR48

/-! The same mixed Case3 construction, now retaining the original common
Levi intersection and literal beta trace. The actual aligned 3 minus2
virtual is constructed from both Branch outputs. CommonVirtual's existing
cocycle construction is reused with its original intersection exported.
Branch records are intermediate outputs, not cited background inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCommonLeviR48
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct VirtualDiagonalCentralizer
open EvenDOriginalCommonBranchR46 EvenDOriginalCommonOrdinaryR47
open CoprimeMultiplicitySourceGeometryR2 CocycleCoverGeometryR2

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

theorem original_two_branch_Levi_full_stabilizer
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
  have hC : centralizer N=⊥ := full_centralizer_trivial chi hcentre
  have hCH : centralizer N ≤ H := by rw [hC]; exact bot_le
  have hproperH : N ⊓ H < N :=
    EvenDOriginalCommonLowerR46.original_common_proper chi H M hM hproper
  obtain ⟨v2,hv2,hp2⟩ := exists_virtual chi H M R E s P2 hcentre
  obtain ⟨v3,hv3,hp3⟩ := exists_virtual chi H M R E s P3 hcentre
  have hcover := EvenDOriginalFullSupplementR46.original_full_supplement
    N H L2 L3 A2 A3 P2.hLH P3.hLH rfl rfl hindex2 hindex3
  obtain ⟨theta,ht,hs,hfields,hinv,v,hv,hp⟩ :=
    EvenDOriginalAlignedCommonVirtualR46.original_aligned_virtual
    N H L2 L3 A2 A3 P2.hLH P3.hLH
    (contains_normal chi H M R E s P2 hM)
    (contains_normal chi H M R E s P3 hM) rfl rfl hindex2 hindex3
    hCH hC chiN (EvenDOriginalCommonNormalR46.upper_invariant chi hcentre)
    RN EN s (unique_in_coordinates chi H M hM hcentre R E s hUnique)
    (stability_in_coordinates chi H M hM hcentre E hStable)
    (covariance_in_coordinates chi H M hM hcentre R E hCovariance)
    (galois_in_coordinates chi H M hM hcentre R E hGalois)
    (theta chi H M R E s P2 hcentre) (theta chi H M R E s P3 hcentre)
    (source chi H M R E s P2 hM hcentre)
    (source chi H M R E s P3 hM hcentre)
    v2 v3 hv2 hv3 hp2 hp3

  obtain ⟨P,f0,hcoord,hlow,hfield⟩ :=
    CommonVirtualOriginalIntersectionR48.exists_original_intersection N H hcover hproperH hCH
      chiN theta (EvenDOriginalCommonNormalR46.upper_invariant chi hcentre)
      hinv hfields v hv hp hBrauer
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
    htrace (EvenDOriginalFullStabilizerReturnR48.original_full_action_image chi hcentre)
  let em : M ≃* (N ⊓ H : Subgroup (fullAmbient chi)) := eM.trans (intersectionEquiv N H)
  let f : M ≃* (P0.normal ⊓ P0.lower : Subgroup P0.ambient) := em.trans f0
  refine ⟨beta,hbeta,hsOriginal,P0,f,?_,?_,?_⟩
  · intro m
    change eN.symm (P.normalEquiv ⟨(f0 (em m)).val,(f0 (em m)).property.1⟩)=(m : S)
    rw [hcoord]
    change eN.symm (eN m.val)=m.val
    exact eN.symm_apply_apply _
  · intro m
    change P.pair.alpha.character (f0 (em m))=beta.realization.character m
    rw [hlow]
    simp only [em,eM,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,
      Irr.realization_character,pullbackIrr_apply]
  · change P.pair.alpha.field=beta.field
    exact hfield.trans (VirtualCentralizer.pullbackIrr_field _ beta)

end Feit.EvenDOriginalCommonLeviR48
