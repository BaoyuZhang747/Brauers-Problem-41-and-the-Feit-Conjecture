import Feit.EvenDOriginalAlignedCommonVirtualR46
import Feit.CommonVirtualMatchedR43

/-! Consume the actual aligned common-fibre 3 minus 2 virtual character to
obtain the matched-pair conclusion for the SAME original normal group and
full actor image. No complement of the full lower stabilizer, chosen scalar
cocycle, extension pair or matched-pair conclusion is assumed. The precise
original branch/source application inputs remain explicit. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalAlignedCommonMatchedR46
open VirtualDiagonalCentralizer VirtualFiberProduct EvenDTrialityCommonFibreR43
open EvenDOriginalCommonFibreTransportR46 EvenDOriginalFullSupplementR46
open EvenDOriginalAlignedCommonVirtualR46
open CoprimeMultiplicitySourceGeometryR2 CocycleCoverGeometryR2

variable {A : Type} [Group A] [Finite A]
  (N H L2 L3 : Subgroup A) [N.Normal]
  (Actor2 Actor3 : Subgroup (A ⧸ N))
  (hL2 : L2 ≤ H) (hL3 : L3 ≤ H)
  (hN2 : N ⊓ H ≤ L2) (hN3 : N ⊓ H ≤ L3)
  (himage2 : L2.map (quotientProjection N)=Actor2)
  (himage3 : L3.map (quotientProjection N)=Actor3)
  (hindex2 : Actor2.index=3) (hindex3 : Actor3.index=2)

include himage2 himage3 hindex2 hindex3 in
/-- The full original actor obtains a matched pair from the aligned two-branch
geometry. Properness is inherited from a constructed branch with the same
normal intersection, and the full supplement is derived from its two images. -/
theorem original_aligned_matched
    (hC : centralizer N ≤ H) (htriv : centralizer N=⊥)
    (chi : Irr N)
    (hchi : ∀ a : A, ∀ n : N, chi (conjugationAction N a n)=chi n)
    (R : (N.subgroupOf H → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (N → cyclotomicClosure))
    (series : Set (Irr (N.subgroupOf H))) (s : ℕ)
    (hUnique : ∃! theta : Irr (N.subgroupOf H), theta ∈ series ∧
      ∀ n, chi n=((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ))
    (hseries : ∀ (h : H) (theta : Irr (N.subgroupOf H)), theta ∈ series →
      Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) theta ∈ series)
    (hCovariance : ∀ (h : H) (theta : Irr (N.subgroupOf H)), theta ∈ series → ∀ n : N,
      R (Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) theta).closureValue n=
        R theta.closureValue (conjugationAction N h.val n))
    (hGalois : ∀ (theta : Irr (N.subgroupOf H)), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        R (fun m => tau (theta.closureValue m)) n=tau (R theta.closureValue n))
    (theta2 : Irr (N.subgroupOf L2)) (theta3 : Irr (N.subgroupOf L3))
    (hsource2 : pullbackIrr (normalEquiv N H L2 hL2 hN2).symm theta2 ∈ series ∧
      ∀ n, chi n=((-1 : cyclotomicClosure)^s *
        R (pullbackIrr (normalEquiv N H L2 hL2 hN2).symm theta2).closureValue n : ℂ))
    (hsource3 : pullbackIrr (normalEquiv N H L3 hL3 hN3).symm theta3 ∈ series ∧
      ∀ n, chi n=((-1 : cyclotomicClosure)^s *
        R (pullbackIrr (normalEquiv N H L3 hL3 hN3).symm theta3).closureValue n : ℂ))
    (v2 : VirtualCharacter (VirtualDiagonalCentralizer.Ambient N L2))
    (v3 : VirtualCharacter (VirtualDiagonalCentralizer.Ambient N L3))
    (hvalues2 : ∀ z, VirtualCharacter.character v2 z ∈ theta2.field)
    (hvalues3 : ∀ z, VirtualCharacter.character v3 z ∈ theta3.field)
    (hpair2 : characterInnerProduct
      (fun x : N × N.subgroupOf L2 => VirtualCharacter.character v2
        (normalProductInclusion N L2 x)) (fun x => chi x.1 * star (theta2 x.2))=1)
    (hpair3 : characterInnerProduct
      (fun x : N × N.subgroupOf L3 => VirtualCharacter.character v3
        (normalProductInclusion N L3 x)) (fun x => chi x.1 * star (theta3 x.2))=1)
    (hproper2 : N ⊓ L2 < N)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ theta : Irr (N.subgroupOf H), theta ∈ series ∧
      (∀ n, chi n=((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ)) ∧
      ∃ P : CyclotomicMatchedPairRealization N chi.realization (conjugationImage N),
        P.pair.alpha.field=theta.field := by
  have hproper : N ⊓ H < N := by
    have heq : N ⊓ H=N ⊓ L2 := le_antisymm
      (fun x hx => ⟨hx.1,hN2 hx⟩) (fun x hx => ⟨hx.1,hL2 hx.2⟩)
    rw [heq]
    exact hproper2
  have hcover := original_full_supplement N H L2 L3 Actor2 Actor3
    hL2 hL3 himage2 himage3 hindex2 hindex3
  obtain ⟨theta,htheta,hsigned,hfields,hinv,beta,hvalues,hpair⟩ :=
    original_aligned_virtual N H L2 L3 Actor2 Actor3 hL2 hL3 hN2 hN3
      himage2 himage3 hindex2 hindex3 hC htriv chi hchi R series s hUnique
      hseries hCovariance hGalois theta2 theta3 hsource2 hsource3
      v2 v3 hvalues2 hvalues3 hpair2 hpair3
  obtain ⟨Z,cZ,fZ,alpha,_,_,_,_,_,_,haction,Q,_,hfield⟩ :=
    CommonVirtualMatchedR43.exists_matched_from_virtual N H hcover hproper hC
      chi theta hchi hinv hfields beta hvalues hpair hBrauer
  letI : CommGroup Z := cZ
  letI : Finite Z := fZ
  let P : CyclotomicMatchedPairRealization N chi.realization (conjugationImage N) := {
    ambient := CentralCocycleExtension.Extension N alpha
    normal := CentralCocycleExtension.normal N alpha
    lower := CentralCocycleExtension.lower N alpha H
    normalEquiv := (CentralCocycleExtension.normalEquiv N alpha).symm
    actionGroup := conjugationImage (CentralCocycleExtension.normal N alpha)
    pair := Q
    action_image := haction }
  exact ⟨theta,htheta,hsigned,P,hfield⟩

end Feit.EvenDOriginalAlignedCommonMatchedR46
