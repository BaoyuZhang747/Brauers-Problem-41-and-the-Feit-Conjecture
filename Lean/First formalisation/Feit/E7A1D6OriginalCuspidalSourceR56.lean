import Feit.E7A1D6ConstructedNonlinearSourceR55
import Feit.CarterOriginalSupportConditionalR15
import Feit.E8OriginalCuspidalTransferR49

/-! The original nonlinear source lambda=kappa*psi uses the SAME rational
adjoint D4 model, quotient pi and actual proper radicals. Odd characteristic
and square-one kappa force triviality on these radicals. The existing exact
fixed-vector transfer then derives cuspidality of this literal lambda.
Actual adjoint radical correspondence and its published cuspidality remain
precise original inputs; no arbitrary fixed-point quotient is surjective. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalCuspidalSourceR56
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open Representation

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hproduct : ReducedWordProductSignature C p) (hp2 : p.Coprime 2)
  (J : Finset I) (kappa : C.levi J →* ℂˣ)
  (hsquare : ∀ l, kappa l ^ 2 = 1)

include hstruct hproduct hp2 hsquare in
/-- Every actual radical has odd order, so its quadratic twist is trivial. -/
theorem original_quadratic_radical_trivial (K : Finset I) :
    ∀ u : (C.radical b K).subgroupOf (C.levi J), kappa u.val = 1 := by
  have hR : IsPGroup p ((C.radical b K).subgroupOf (C.levi J)) :=
    (CarterOriginalSupportConditionalR15.radical_isPGroup
      C hstruct.2.2.2.2.1 (hproduct hstruct) K).comap_subtype
  intro u
  obtain ⟨v, hv⟩ := (hR.powEquiv hp2).surjective u
  have hu : (v : C.levi J) ^ 2 = (u : C.levi J) := congrArg Subtype.val hv
  rw [← hu, map_pow, hsquare]

include hstruct hproduct hp2 hsquare in
/-- Apply the published adjoint cuspidal model along the SAME radical maps.
Only those radical maps, not surjectivity of the whole quotient, are used. -/
theorem original_nonlinear_cuspidal {H : Type*} [Group H] {d : ℕ}
    (psiQ : Representation ℚ H (Fin d → ℚ)) (pi : C.levi J →* H)
    (Ua : Finset I → Subgroup H)
    (hU : ∀ K, K ⊂ J → ((C.radical b K).subgroupOf (C.levi J)).map pi = Ua K)
    (hcusp : ∀ K, K ⊂ J → ∀ v : Fin d → ℂ,
      (∀ u : Ua K, coordinateScalarExtension (algebraMap ℚ ℂ) psiQ u.val v = v) →
        v = 0) :
    Cuspidal C J
      (E7A1D6ConstructedNonlinearSourceR55.original_representation psiQ pi kappa) := by
  intro K hK v hv
  apply hcusp K hK v
  exact (E8OriginalCuspidalTransferR49.original_radical_fixed_iff
    pi ((C.radical b K).subgroupOf (C.levi J)) (Ua K) (hU K hK) kappa
    (original_quadratic_radical_trivial C hstruct hproduct hp2 J kappa hsquare K)
    (coordinateScalarExtension (algebraMap ℚ ℂ) psiQ) v).mp hv

end Feit.E7A1D6OriginalCuspidalSourceR56
