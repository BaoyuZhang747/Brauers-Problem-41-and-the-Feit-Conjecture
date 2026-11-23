import Feit.ProperLeviFrobeniusComparisonR35
import Feit.SourceMixedOriginalCommonCoverR9

/-! The fixed original character and lower character are carried through the
same compact-support action.  The ordinary equivariant projection joins the
raw BDR and DL inputs, and the independent rank sign gives the contraction
used by the retained generated-cover endpoint.  Original action, coordinate
and selected-character hypotheses are supplied by the native source callers. -/
noncomputable section
set_option Elab.async false
namespace Feit.SourceNoGraphComparisonCoverR36
open CategoryTheory ClassicalCompactSupportInterfaceR8 CentralCocycleExtension

variable {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
variable {A Nsrc Msrc : Type} [Group A] [Finite A]
  [Group Nsrc] [Finite Nsrc] [Group Msrc] [Finite Msrc]
variable (N B : Subgroup A) [N.Normal]
  (eN : Nsrc ≃* N) (eM : Msrc ≃* (N ⊓ B : Subgroup A))
  (phi : A →* MulAut Nsrc)
  (he : ∀ a n, eN (phi a n) = conjugationAction N a (eN n))
  (chi : Irr Nsrc) (beta : Irr Msrc)

local notation "lower0" => SkewLeviOriginalContractionTransportR9.lowerEquiv N B eM
local notation "A0" => SkewLeviFiberCoverRestrictionR9.cover N B
local notation "N0" => SkewLeviFiberCoverRestrictionR9.normal N B
local notation "B0" => SkewLeviFiberCoverRestrictionR9.lower N B
local notation "eCoverN" => SkewLeviFiberCoverRestrictionR9.normalEquiv N B
local notation "eCoverM" => SkewLeviFiberCoverRestrictionR9.lowerIntersectionEquiv N B
local notation "chi0" => VirtualFiberProduct.pullbackIrr eCoverN (VirtualFiberProduct.pullbackIrr eN.symm chi)
local notation "beta0" => VirtualFiberProduct.pullbackIrr eCoverM (VirtualFiberProduct.pullbackIrr (MulEquiv.symm lower0) beta)
local notation "normalMap" => MonoidHom.comp (OddDualityFiberGeometryR2.normalInclusion N B) (MulEquiv.toMonoidHom (MulEquiv.prodCongr eN eM))

include he in
/-- Raw same-C comparison inputs produce the complete cover for the same chi and beta. -/
theorem exists_cover_of_bdr_projection
    (hp : p.Prime) (C : PublishedCompactSupport k p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hInt : IntegerTraceInput C) (ell : CoefficientPrime p) (X : Geometry k)
    (action : OddDualityFiberGeometryR2.Ambient N B →* Aut X.obj)
    (hC : VirtualDiagonalCentralizer.centralizer N ≤ B)
    (hdiag : ∀ c : VirtualDiagonalCentralizer.centralizer N,
      action (VirtualDiagonalCentralizer.diagonalInclusion N B hC c) = 1)
    (D : CompactSupportEquivariantContextR9.Input k (Nsrc × Msrc))
    (R : (Msrc → cyclotomicClosure) →ₗ[cyclotomicClosure] (Nsrc → cyclotomicClosure))
    (series : Set (Irr Msrc)) (hseries : beta ∈ series) (bdShift rank : ℕ)
    (hBDR : ∀ theta : Irr Msrc, theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x => eulerTrace C X ell action (normalMap x)) (theta : Msrc → ℂ) =
          fun n => (-1 : ℂ)^bdShift * FiniteBimoduleContractionR8.contract
            (eulerTrace C D.source ell D.sourceAction) (theta : Msrc → ℂ) n)
    (hDL : ∀ theta : Irr Msrc, theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (eulerTrace C D.target ell D.targetAction) (theta : Msrc → ℂ) =
          fun n => (R theta.realization.closureCharacter n : ℂ))
    (hSigned : ∀ n, chi n = (-1 : ℂ)^rank * (R beta.realization.closureCharacter n : ℂ))
    (hproper : N ⊓ B < N)
    (hfix : ∀ b : B, Irr.automorphism (phi b.val) chi = chi)
    (hbeta : ∀ b : B, ∀ m : Msrc,
      beta (eM.symm (CoprimeMultiplicitySourceGeometryR2.intersectionAction N B b (eM m))) = beta m)
    (hfields : chi.field ≤ beta.field)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ (Z : Type) (cZ : CommGroup Z) (fZ : Finite Z),
      letI : CommGroup Z := cZ
      letI : Finite Z := fZ
      ∃ α : NormalizedCentralCocycle (A0 ⧸ N0) Z,
        Function.Surjective (projection N0 α) ∧
        Function.Injective (normalInclusion N0 α) ∧
        (∀ n : N0, projection N0 α (normalInclusion N0 α n) = (n : A0)) ∧
        lower N0 α B0 = (B0).comap (projection N0 α) ∧
        normal N0 α ⊔ lower N0 α B0 = ⊤ ∧
        normal N0 α ⊓ lower N0 α B0 = ((B0).subgroupOf N0).map (normalInclusion N0 α) ∧
        normal N0 α ⊓ lower N0 α B0 < normal N0 α ∧
        (projection N0 α).ker ≤ Subgroup.center (Extension N0 α) ∧
        Subgroup.centralizer (normal N0 α : Set (Extension N0 α)) =
          (Subgroup.centralizer (N0 : Set A0)).comap (projection N0 α) ∧
        Subgroup.centralizer (normal N0 α : Set (Extension N0 α)) ≤ lower N0 α B0 ∧
        ∃ Xc : Irr (Extension N0 α), ∃ Yc : Irr (lower N0 α B0),
          (∀ n : N0, Xc (normalInclusion N0 α n) = chi0 n) ∧
          (∀ m : (N0).subgroupOf B0, Yc (lowerNormalInclusion N0 α B0 m) = beta0 m) ∧
          (∀ c : Subgroup.centralizer (normal N0 α : Set (Extension N0 α)),
            Xc c.val / Xc 1 =
              Yc ⟨c.val, centralizer_normal_le_lower N0 α B0
                (SkewLeviFiberCoverRestrictionR9.centralizer_le_lower N B hC) c.property⟩ / Yc 1) ∧
          (∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
            FixesFieldInCyclotomicClosure (beta0).field sigma →
            ∃ tau : (Extension N0 α ⧸ normal N0 α) →* ℂˣ,
              Irr.galoisConjugate (hBrauer (Extension N0 α)) sigma Xc =
                Xc.twist (tau.comp (QuotientGroup.mk' (normal N0 α))) ∧
              Irr.galoisConjugate (hBrauer (lower N0 α B0)) sigma Yc =
                Yc.twist (tau.comp ((QuotientGroup.mk' (normal N0 α)).comp (lower N0 α B0).subtype))) := by
  have hcomparison := ProperLeviFrobeniusComparisonR35.comparison_from_equivariant_projection
    hp C hSupport hIso ell X action normalMap D R series bdShift hBDR hDL beta hseries
  have hsign : (-1 : ℂ)^rank * (-1 : ℂ)^rank = 1 := by
    rw [← mul_pow]
    simp
  have hR (n : Nsrc) : (R beta.realization.closureCharacter n : ℂ) = (-1 : ℂ)^rank * chi n := by
    calc
      (R beta.realization.closureCharacter n : ℂ) = 1 * (R beta.realization.closureCharacter n : ℂ) := (one_mul _).symm
      _ = ((-1 : ℂ)^rank * (-1 : ℂ)^rank) * (R beta.realization.closureCharacter n : ℂ) := by rw [hsign]
      _ = (-1 : ℂ)^rank * chi n := by rw [hSigned, mul_assoc]
  have hcontract : FiniteBimoduleContractionR8.contract
      (fun x : Nsrc × Msrc => eulerTrace C X ell action
        (OddDualityFiberGeometryR2.normalInclusion N B (eN x.1, eM x.2)))
      (beta : Msrc → ℂ) = fun n => (-1 : ℂ)^(bdShift + rank) * chi n := by
    refine hcomparison.trans ?_
    funext n
    rw [hR, pow_add, mul_assoc]
  have hupper : ∀ b : B, ∀ n : N,
      VirtualFiberProduct.pullbackIrr eN.symm chi (conjugationAction N b.val n) =
        VirtualFiberProduct.pullbackIrr eN.symm chi n := by
    run_tac
      let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedOriginalCommonCoverR9
        `Feit.SourceMixedOriginalCommonCoverR9.invariant_transport
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        exact $(Lean.mkIdent declaration) $(Lean.mkIdent `N) $(Lean.mkIdent `B)
          $(Lean.mkIdent `eN) $(Lean.mkIdent `phi) $(Lean.mkIdent `he)
          $(Lean.mkIdent `chi) $(Lean.mkIdent `hfix)))
  have hlower : ∀ b : B, ∀ m : N.subgroupOf B,
      VirtualFiberProduct.pullbackIrr (lower0).symm beta (conjugationAction (N.subgroupOf B) b m) =
        VirtualFiberProduct.pullbackIrr (lower0).symm beta m := by
    run_tac
      let declaration := Lean.mkPrivateNameCore `Feit.SourceMixedOriginalCommonCoverR9
        `Feit.SourceMixedOriginalCommonCoverR9.lower_invariant_transport
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        exact $(Lean.mkIdent declaration) $(Lean.mkIdent `N) $(Lean.mkIdent `B)
          $(Lean.mkIdent `eM) $(Lean.mkIdent `beta) $(Lean.mkIdent `hbeta)))
  exact SkewLeviGeneratedCoverEndpointR9.exists_finite_central_cover
    C X ell N B hC action hdiag (bdShift + rank)
    (VirtualFiberProduct.pullbackIrr eN.symm chi) (VirtualFiberProduct.pullbackIrr (lower0).symm beta)
    hp hInt hproper hupper hlower
    (by simpa only [VirtualCentralizer.pullbackIrr_field] using hfields)
    (SkewLeviOriginalContractionTransportR9.signed_contraction N B C X ell action
      eN eM chi beta (bdShift + rank) hcontract) hBrauer

end Feit.SourceNoGraphComparisonCoverR36
