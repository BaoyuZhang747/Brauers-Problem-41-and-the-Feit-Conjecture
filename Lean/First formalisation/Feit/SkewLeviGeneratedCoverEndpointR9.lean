import Feit.SkewLeviCoverCharacterTransportR9
import Feit.SkewLeviCoverCompactSupportR9
import Feit.SkewLeviSignedVirtualProjectiveR9

/-! The finite common central cover of the actual generated subgroup N join B.
All compact-support data are the original action on the same Geometry X.
The one signed contraction and the original lower-character guards stay
explicit; no whole-ambient invariance or geometric comparison is assumed
from the generated-cover coordinate equivalence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SkewLeviGeneratedCoverEndpointR9
open ClassicalCompactSupportInterfaceR8 CentralCocycleExtension
variable {k : Type} [Field k] {p : ℕ}
  (C : PublishedCompactSupport k p) (X : Geometry k) (ell : CoefficientPrime p)
  {A : Type} [Group A] [Finite A] (N B : Subgroup A) [N.Normal]
  (hC : VirtualDiagonalCentralizer.centralizer N ≤ B)
  (a : OddDualityFiberGeometryR2.Ambient N B →* CategoryTheory.Aut X.obj)
  (hd : ∀ c : VirtualDiagonalCentralizer.centralizer N,
    a (VirtualDiagonalCentralizer.diagonalInclusion N B hC c)=1)
  (s : ℕ) (chi : Irr N) (theta : Irr (N.subgroupOf B))
local notation "A0" => SkewLeviFiberCoverRestrictionR9.cover N B
local notation "N0" => SkewLeviFiberCoverRestrictionR9.normal N B
local notation "B0" => SkewLeviFiberCoverRestrictionR9.lower N B
local notation "eN" => SkewLeviFiberCoverRestrictionR9.normalEquiv N B
local notation "eM" => SkewLeviFiberCoverRestrictionR9.lowerIntersectionEquiv N B
local notation "hC0" => SkewLeviFiberCoverRestrictionR9.centralizer_le_lower N B hC
local notation "a0" => SkewLeviCoverCompactSupportR9.action X N B a
local notation "hd0" => SkewLeviCoverCompactSupportR9.diagonal_identity X N B a hC hd
local notation "chi0" => VirtualFiberProduct.pullbackIrr eN chi
local notation "theta0" => VirtualFiberProduct.pullbackIrr eM theta

include hd in
/-- Both extensions, the entire centralizer, and the common Galois return
are obtained for the actual generated cover from the SAME original contraction. -/
theorem exists_finite_central_cover [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (hInt : IntegerTraceInput C)
    (hproper : N ⊓ B < N)
    (hinv : ∀ b : B, ∀ n : N, chi (conjugationAction N b.val n)=chi n)
    (hinv₀ : ∀ b : B, ∀ m : N.subgroupOf B,
      theta (conjugationAction (N.subgroupOf B) b m)=theta m)
    (hfields : chi.field ≤ theta.field)
    (hcontract : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell a
        (VirtualDiagonalCentralizer.normalProductInclusion N B x)) (theta : _ → ℂ)=
      fun n => (-1:ℂ)^s*chi n)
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
        ∃ X : Irr (Extension N0 α), ∃ Y : Irr (lower N0 α B0),
          (∀ n : N0, X (normalInclusion N0 α n) = chi0 n) ∧
          (∀ m : (N0).subgroupOf B0, Y (lowerNormalInclusion N0 α B0 m) = theta0 m) ∧
          (∀ c : Subgroup.centralizer (normal N0 α : Set (Extension N0 α)),
            X c.val / X 1 =
              Y ⟨c.val, centralizer_normal_le_lower N0 α B0 hC0 c.property⟩ / Y 1) ∧
          (∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
            FixesFieldInCyclotomicClosure (theta0).field σ →
            ∃ a : (Extension N0 α ⧸ normal N0 α) →* ℂˣ,
              Irr.galoisConjugate (hBrauer (Extension N0 α)) σ X =
                X.twist (a.comp (QuotientGroup.mk' (normal N0 α))) ∧
              Irr.galoisConjugate (hBrauer (lower N0 α B0)) σ Y =
                Y.twist (a.comp ((QuotientGroup.mk' (normal N0 α)).comp (lower N0 α B0).subtype))) := by
  exact SkewLeviSignedVirtualProjectiveR9.exists_finite_central_cover
    C X ell N0 B0 hC0 a0 hd0 s chi0 theta0 hp hInt
    (SkewLeviFiberCoverRestrictionR9.normal_sup_lower N B)
    (SkewLeviCoverCharacterTransportR9.proper N B hproper)
    (SkewLeviCoverCharacterTransportR9.upper_invariant N B chi hinv)
    (SkewLeviCoverCharacterTransportR9.lower_invariant N B theta hinv₀)
    (SkewLeviCoverCharacterTransportR9.fields N B chi theta hfields)
    (SkewLeviCoverCompactSupportR9.signed_contraction C X ell N B a chi theta s hcontract)
    hBrauer

end Feit.SkewLeviGeneratedCoverEndpointR9
