import Feit.EvenDTrialityCommonFibreR43
import Feit.CommonVirtualMatchedR43

/-!
Current even-D4 triality ED4-O17--O21: the two actual geometric virtual
characters are combined in their single fibre product, then the resulting
finite central cover supplies fixed Brauer models and a matched pair.
The same original lower character, its field, and the full original ambient
conjugation image are preserved. The preimage-actor geometry and geometric
virtual inputs are explicit unfinished original applications, not literature
axioms and not a claim that the whole triality proposition is complete.
-/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDTrialityMatchedR43
open CentralCocycleExtension
open CoprimeMultiplicitySourceGeometryR2 CocycleCoverGeometryR2
open VirtualDiagonalCentralizer EvenDTrialityCommonFibreR43

theorem exists_matched_from_two_fibre_characters
    {A : Type} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
    (hcover : N ⊔ H = ⊤) (hproper : N ⊓ H < N)
    (hC : centralizer N ≤ H) (htriv : centralizer N = ⊥)
    (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (hinvLower : ∀ h : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) h m) = theta m)
    (hfields : chi.field ≤ theta.field)
    (B2 B3 : Subgroup (A ⧸ N)) (hindex2 : B2.index = 3) (hindex3 : B3.index = 2)
    (v2 : VirtualCharacter (preimageActor N H B2))
    (v3 : VirtualCharacter (preimageActor N H B3))
    (hvalues2 : ∀ d, VirtualCharacter.character v2 d ∈ theta.field)
    (hvalues3 : ∀ d, VirtualCharacter.character v3 d ∈ theta.field)
    (hpair2 : characterInnerProduct
      (fun x : N × N.subgroupOf H => VirtualCharacter.character v2
        (intoSubgroup N H (preimageActor N H B2) (normal_le_preimageActor N H B2) x))
      (fun x => chi x.1 * star (theta x.2)) = 1)
    (hpair3 : characterInnerProduct
      (fun x : N × N.subgroupOf H => VirtualCharacter.character v3
        (intoSubgroup N H (preimageActor N H B3) (normal_le_preimageActor N H B3) x))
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
          (centralizer N).comap (projection N alpha) ∧
        (conjugationImage (normal N alpha)).map
          (MulAut.congr (normalEquiv N alpha).symm).toMonoidHom = conjugationImage N ∧
        ∃ P : CyclotomicMatchedPairData (normal N alpha) (lower N alpha H)
            (normalCharacter N alpha chi.realization) (conjugationImage (normal N alpha)),
          P.alpha = intersectionCharacter N alpha H
            (theta.realization.pullbackOfEquiv (intersectionEquiv N H).symm) ∧
          P.alpha.field = theta.field := by
  obtain ⟨beta, hv, hp⟩ := exists_virtual_on_diagonal_quotient N H hC htriv chi theta
    hinv hinvLower (preimageActor N H B2) (preimageActor N H B3)
    (normal_le_preimageActor N H B2) (normal_le_preimageActor N H B3)
    ((preimageActor_index N H hcover B2).trans hindex2)
    ((preimageActor_index N H hcover B3).trans hindex3)
    v2 v3 hvalues2 hvalues3 hpair2 hpair3
  exact CommonVirtualMatchedR43.exists_matched_from_virtual N H hcover hproper hC
    chi theta hinv hinvLower hfields beta hv hp hBrauer

end Feit.EvenDTrialityMatchedR43
