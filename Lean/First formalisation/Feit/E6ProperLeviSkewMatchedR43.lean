import Feit.CommonVirtualMatchedR43

/-! E6 proper-Levi G5/B1--B5: the retained signed cohomological
contraction now yields an actual cyclotomic matched pair on its finite
central cover. The same original normal group and lower character, whole
centralizer and transported action image are retained.

The actual scheme action, signed contraction, original supplement and
invariance remain internal geometric obligations of routes O4 and O8.
They are NOT new background inputs. No relation is concluded for either
odd twisted anti-line exception, and no nonsplit kernel factor is killed.
-/

noncomputable section
set_option Elab.async false
namespace Feit.E6ProperLeviSkewMatchedR43
open ClassicalCompactSupportInterfaceR8 CentralCocycleExtension
open CoprimeMultiplicitySourceGeometryR2 CocycleCoverGeometryR2

theorem exists_matched_from_signed_contraction
    {k : Type} [Field k] {p : ℕ} [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (C : PublishedCompactSupport k p) (hInt : IntegerTraceInput C)
    (X : Geometry k) (ell : CoefficientPrime p)
    {A : Type} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
    (hcover : N ⊔ H = ⊤) (hproper : N ⊓ H < N)
    (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (action : OddDualityFiberGeometryR2.Ambient N H →* CategoryTheory.Aut X.obj)
    (hdiag : ∀ c : VirtualDiagonalCentralizer.centralizer N,
      action (VirtualDiagonalCentralizer.diagonalInclusion N H hC c) = 1)
    (s : ℕ) (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (hinvLower : ∀ h : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) h m) = theta m)
    (hfields : chi.field ≤ theta.field)
    (hcontract : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell action
        (VirtualDiagonalCentralizer.normalProductInclusion N H x)) (theta : _ → ℂ) =
      fun n => (-1 : ℂ)^s * chi n)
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
  exact CommonVirtualMatchedR43.exists_matched_from_virtual N H hcover hproper hC
    chi theta hinv hinvLower hfields
    (SkewLeviSignedVirtualR8.signedVirtual C X ell N H hC action hdiag s)
    (SkewLeviSignedVirtualR8.signed_field C X ell N H hC action hdiag s hp hInt theta.field.toSubfield)
    (SkewLeviSignedVirtualProjectiveR9.product_pairing_one
      C X ell N H hC action hdiag s chi theta hcontract) hBrauer

end Feit.E6ProperLeviSkewMatchedR43
