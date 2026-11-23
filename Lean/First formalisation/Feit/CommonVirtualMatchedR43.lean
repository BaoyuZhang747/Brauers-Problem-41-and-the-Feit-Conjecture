import Feit.E6ProperLeviFixedModelBridgeR43
import Feit.SkewLeviSignedVirtualProjectiveR9
import Feit.OriginalOppositeParabolicRealizationR13

/-! A prescribed virtual character with the actual pairing one yields a
finite central cover and a matched pair on the original normal/intersection
coordinates. The common scalar on the full centralizer and both fixed-model
returns are derived from the retained virtual-projective character theorem.
This reusable join serves the E6 proper-Levi and even-D/triality deductions;
there is no trivial-centralizer, cyclic-quotient or split-cover hypothesis.
-/

noncomputable section
set_option Elab.async false
namespace Feit.CommonVirtualMatchedR43
open CentralCocycleExtension
open CoprimeMultiplicitySourceGeometryR2 CocycleCoverGeometryR2

theorem exists_matched_from_virtual
    {A : Type} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
    (hcover : N ⊔ H = ⊤) (hproper : N ⊓ H < N)
    (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (hinvLower : ∀ h : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) h m) = theta m)
    (hfields : chi.field ≤ theta.field)
    (Vchar : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N H hC))
    (hvalues : ∀ q, VirtualCharacter.character Vchar q ∈ theta.field)
    (hpairing : characterInnerProduct
      (fun x : N × N.subgroupOf H => VirtualCharacter.character
        (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N H hC)
          (VirtualDiagonalCentralizer.quotientMap_surjective N H hC) Vchar)
        (VirtualDiagonalCentralizer.normalProductInclusion N H x))
      (fun x => chi x.1 * star (theta x.2)) = 1)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ (Z : Type) (cZ : CommGroup Z) (fZ : Finite Z),
      letI : CommGroup Z := cZ
      letI : Finite Z := fZ
      ∃ alpha : NormalizedCentralCocycle (A ⧸ N) Z,
        Function.Surjective (projection N alpha) ∧
        Function.Injective (normalInclusion N alpha) ∧
        (∀ n : N, projection N alpha (normalInclusion N alpha n) = n.val) ∧
        lower N alpha H = H.comap (projection N alpha) ∧
        (projection N alpha).ker ≤ Subgroup.center (Extension N alpha) ∧
        Subgroup.centralizer (normal N alpha : Set (Extension N alpha)) =
          (Subgroup.centralizer (N : Set A)).comap (projection N alpha) ∧
        (conjugationImage (normal N alpha)).map
          (MulAut.congr (normalEquiv N alpha).symm).toMonoidHom = conjugationImage N ∧
        ∃ P : CyclotomicMatchedPairData (normal N alpha) (lower N alpha H)
            (normalCharacter N alpha chi.realization) (conjugationImage (normal N alpha)),
          P.alpha = intersectionCharacter N alpha H
            (theta.realization.pullbackOfEquiv (intersectionEquiv N H).symm) ∧
          P.alpha.field = theta.field := by
  obtain ⟨Z, cZ, fZ, alpha, hproj, hinj, hnormal, hlower, hsup, _, hproperCover,
      hcentralKernel, hcentralCover, hcentralLower, U, V, hU, hV, hnorm, hret⟩ :=
    VirtualProjective.exists_finite_central_cover N H hcover hC hproper
      chi theta hinv hinvLower hfields Vchar hvalues hpairing hBrauer
  letI : CommGroup Z := cZ
  letI : Finite Z := fZ
  let beta := theta.realization.pullbackOfEquiv (intersectionEquiv N H).symm
  let betaCover := intersectionCharacter N alpha H beta
  have hbeta : betaCover.field = theta.field :=
    (intersectionCharacter_field N alpha H beta).trans
      ((theta.realization.pullback_field _ (intersectionEquiv N H).symm.surjective).trans
        theta.realization_field)
  have hUoriginal (n : normal N alpha) :
      U n.val = (normalCharacter N alpha chi.realization).character n := by
    obtain ⟨x, rfl⟩ := (normalEquiv N alpha).surjective n
    change U (normalInclusion N alpha x) =
      chi.realization.character ((normalEquiv N alpha).symm ((normalEquiv N alpha) x))
    rw [MulEquiv.symm_apply_apply]
    exact (hU x).trans (congrFun chi.realization_character x).symm
  have hVoriginal (m : (normal N alpha ⊓ lower N alpha H : Subgroup (Extension N alpha))) :
      V ⟨m.val, m.property.2⟩ = betaCover.character m := by
    obtain ⟨n, hn⟩ := m.property.1
    have hnH : n.val ∈ H := by
      have hh := m.property.2
      rw [← hn] at hh
      exact hh
    let m0 : N.subgroupOf H := ⟨⟨n.val, hnH⟩, n.property⟩
    have he : (⟨m.val, m.property.2⟩ : lower N alpha H) =
        lowerNormalInclusion N alpha H m0 := by
      apply Subtype.ext
      exact hn.symm
    rw [he]
    have hcoord : (intersectionEquiv N H).symm (originalIntersectionEquiv N alpha H m) = m0 := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg Extension.base hn.symm
    change V (lowerNormalInclusion N alpha H m0) =
      theta.realization.character ((intersectionEquiv N H).symm (originalIntersectionEquiv N alpha H m))
    rw [hcoord]
    exact (hV m0).trans (congrFun theta.realization_character m0).symm
  obtain ⟨P, hP, _, _⟩ := E6ProperLeviFixedModelBridgeR43.exists_matched_pair
    (normal N alpha) (lower N alpha H) (normalCharacter N alpha chi.realization)
    betaCover U V hsup hcentralLower hproperCover hUoriginal hVoriginal hnorm
    (hBrauer (Extension N alpha)) (hBrauer (lower N alpha H))
    (by intro sigma hfix; exact hret sigma (by rwa [hbeta] at hfix))
  refine ⟨Z, cZ, fZ, alpha, hproj, hinj, hnormal, hlower, hcentralKernel,
    hcentralCover, transported_action_image N alpha, P, hP, ?_⟩
  rw [hP]
  exact hbeta

end Feit.CommonVirtualMatchedR43
