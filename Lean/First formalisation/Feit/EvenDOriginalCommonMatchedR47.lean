import Feit.EvenDOriginalCommonBranchR46
import Feit.EvenDOriginalCommonOrdinaryR47
import Feit.EvenDOriginalAlignedCommonMatchedR46

/-! Consume BOTH actual conjugated branch constructions in the SAME full
character stabilizer. Original ordinary-series inputs are on S and M;
the common fibre, common selected-character equations, full supplement,
centralizer and properness are derived. The already checked common-fibre
3 minus 2 proof then constructs the matched pair. The original Branch
records are filled by the retained tensor and normal-only BDR producers,
not by an independently matched pair or common virtual character. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCommonMatchedR47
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

/-- Original A2/A3 constructions, original ordinary DL inputs and the
actual quotient image indices imply the full common matched-pair endpoint. -/
theorem original_two_branch_matched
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
    ∃ theta : Irr ((N).subgroupOf H), theta ∈ EN ∧
      (∀ n, chiN n=((-1 : cyclotomicClosure)^s * RN theta.closureValue n : ℂ)) ∧
      ∃ P : CyclotomicMatchedPairRealization N (chiN).realization (conjugationImage N),
        P.pair.alpha.field=theta.field := by
  have hC : centralizer N=⊥ := full_centralizer_trivial chi hcentre
  have hCH : centralizer N ≤ H := by rw [hC]; exact bot_le
  have hproperH : N ⊓ H < N :=
    EvenDOriginalCommonLowerR46.original_common_proper chi H M hM hproper
  have hproper2 : N ⊓ L2 < N :=
    lt_of_le_of_lt (inf_le_inf_left N P2.hLH) hproperH
  obtain ⟨v2,hv2,hp2⟩ := exists_virtual chi H M R E s P2 hcentre
  obtain ⟨v3,hv3,hp3⟩ := exists_virtual chi H M R E s P3 hcentre
  exact EvenDOriginalAlignedCommonMatchedR46.original_aligned_matched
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
    v2 v3 hv2 hv3 hp2 hp3 hproper2 hBrauer

end Feit.EvenDOriginalCommonMatchedR47
