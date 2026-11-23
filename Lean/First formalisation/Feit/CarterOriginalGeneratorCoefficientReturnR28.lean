import Feit.CarterOriginalSupportedCoefficientFixedR24
import Feit.CoinducedSemilinearReturnR13

/-! The coefficient response on the original induced representation is
constructed from fixedness of the original source character. The SAME
pointwise response fixes every positive normalized relative-ray operator.
No cyclic source extension or square-root realization is required. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalGeneratorCoefficientReturnR28
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterOffGammaRawReverseR15
open CarterCoefficientSupportSpaceR16 CoinducedSemilinearReturnR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible rho]

local notation "split" => hgeo.full b J hJ
local notation "Z" => rho.comp (LeviSplit.projection (split))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J)) Z
local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic b J)) Z

private theorem scalarExtension_id :
    coordinateScalarExtension (RingHom.id ℂ) rho = rho := by
  apply MonoidHom.ext
  intro l
  change Matrix.toLin' (LinearMap.toMatrix' (rho l)) = rho l
  exact Matrix.toLin'_toMatrix' (rho l)

include hproduct pin in
/-- One source response is chosen before any normalized generator. It acts
pointwise on the actual induced function space, commutes with the original
group, and fixes every actual normalized positive relative-ray operator. -/
theorem exists_original_generator_return
    (gamma : ℂ ≃+* ℂ)
    (hfix : ∀ l : C.levi J, gamma (rho.character l) = rho.character l) :
    ∃ S : (Fin d → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma] (Fin d → ℂ),
    ∃ AC : CP ≃ₛₗ[RingHomClass.toRingHom gamma] CP,
      (∀ l x, S (rho l x) = rho l (S x)) ∧
      (∀ f : CP, (AC f).val = pointwise gamma S f.val) ∧
      (∀ g f, AC ((R) g f) = (R) g (AC f)) ∧
      ∀ (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho)
        (A : IntertwiningMap R R),
        A ∈ supportSpace (C.parabolic b J) Z
          (C.representative (chosenWeyl C hBN hroot hgeo longest J rho q hq)) →
        A ≠ 0 → ∀ parameter : ℚ, 1 < parameter →
        A.toLinearMap * A.toLinearMap =
          ((parameter : ℂ) - 1) • A.toLinearMap +
            (parameter : ℂ) • (1 : Module.End ℂ CP) →
        ∀ f : CP, AC (A f) = A (AC f) := by
  letI : IsIrreducible (coordinateScalarExtension (RingHom.id ℂ) rho) := by
    rw [scalarExtension_id C J rho]
    infer_instance
  obtain ⟨S, hSraw⟩ := exists_semilinear_return_of_trace (RingHom.id ℂ) rho gamma
    (1 : C.levi J →* ℂˣ) (by
      intro l
      simpa only [MonoidHom.one_apply, Units.val_one, one_mul] using hfix l)
  have hS : ∀ l x, S (rho l x) = rho l (S x) := by
    intro l x
    simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using hSraw l x
  have hZ : ∀ l x, S (Z l x) = Z l (S x) := by
    intro l x
    exact hS ((split).projection l) x
  let AC : CP ≃ₛₗ[RingHomClass.toRingHom gamma] CP :=
    coindEquiv gamma S (C.parabolic b J).subtype Z hZ
  have hAC : ∀ f : CP, (AC f).val = pointwise gamma S f.val := fun _ => rfl
  refine ⟨S, AC, hS, hAC, ?_, ?_⟩
  · intro g f
    exact coindEquiv_right gamma S (C.parabolic b J).subtype Z hZ g f
  · intro q hq A hA hne parameter hparameter hquad f
    exact CarterOriginalSupportedCoefficientFixedR24.ray_supported_fixed
      C hBN hproduct hroot hgeo pin J hJ rho longest q hq A hA hne
      parameter hparameter hquad gamma S hS AC hAC f

end Feit.CarterOriginalGeneratorCoefficientReturnR28
