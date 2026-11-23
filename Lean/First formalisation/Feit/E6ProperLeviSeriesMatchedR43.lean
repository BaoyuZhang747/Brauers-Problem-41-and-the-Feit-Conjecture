import Feit.E6ProperLeviSkewMatchedR43
import Feit.ExceptionalProperLeviSelectedEndpointR33

/-! E6 proper-Levi O2/O3 and G4--G5/B: one signed-series preimage is
chosen from the actual ordinary induction operator. Its field containment,
lower invariance and WHOLE signed cohomological contraction are derived,
then the nontrivial-centralizer finite-cover construction gives an actual
matched-pair realization of the original normal character.

The scheme action and ordinary series/operator comparison remain original
geometric obligations. In particular no chosen lower character, desired
matched relation or coefficient return is a published input. Each E6 route
must supply its own series and actor: neither odd twisted anti-line
exception is supplied by this theorem. The rank sign s and cohomological
comparison sign d stay separate until the existing selection combines them.
-/

noncomputable section
set_option Elab.async false
namespace Feit.E6ProperLeviSeriesMatchedR43
open ClassicalCompactSupportInterfaceR8 CentralCocycleExtension
open CoprimeMultiplicitySourceGeometryR2 CocycleCoverGeometryR2

theorem exists_original_series_realization
    {k : Type} [Field k] {p : ℕ} [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (C : PublishedCompactSupport k p) (hInt : IntegerTraceInput C)
    (X : Geometry k) (ell : CoefficientPrime p)
    {A : Type} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
    (hcover : N ⊔ H = ⊤) (hproper : N ⊓ H < N)
    (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (action : OddDualityFiberGeometryR2.Ambient N H →* CategoryTheory.Aut X.obj)
    (hdiag : ∀ c : VirtualDiagonalCentralizer.centralizer N,
      action (VirtualDiagonalCentralizer.diagonalInclusion N H hC c) = 1)
    (chi : Irr N)
    (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (R : (N.subgroupOf H → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (N → cyclotomicClosure))
    (series : Set (Irr (N.subgroupOf H))) (s d : ℕ)
    (hSigned : ∃! theta : Irr (N.subgroupOf H), theta ∈ series ∧
      ∀ n, chi n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ))
    (hseries : ∀ (h : H) (theta : Irr (N.subgroupOf H)), theta ∈ series →
      Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) theta ∈ series)
    (hCovariance : ∀ (h : H) (theta : Irr (N.subgroupOf H)), theta ∈ series → ∀ n : N,
      R (Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) theta).closureValue n =
        R theta.closureValue (conjugationAction N h.val n))
    (hGalois : ∀ (theta : Irr (N.subgroupOf H)), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        R (fun m => tau (theta.closureValue m)) n = tau (R theta.closureValue n))
    (hComparison : ∀ (theta : Irr (N.subgroupOf H)), theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x => eulerTrace C X ell action
          (VirtualDiagonalCentralizer.normalProductInclusion N H x)) (theta : _ → ℂ) =
        fun n => (-1 : ℂ)^d * (R theta.closureValue n : ℂ))
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ theta : Irr (N.subgroupOf H), theta ∈ series ∧
      (∀ n, chi n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ)) ∧
      ∃ Q : CyclotomicMatchedPairRealization N chi.realization (conjugationImage N),
        Q.pair.alpha.field = theta.field := by
  obtain ⟨theta, htheta, hsigned, hfields, hinvLower, hcontract⟩ :=
    ExceptionalProperLeviSignedSelectionR33.exists_selected_lower
      N H R series chi s d hSigned hinv hseries hCovariance hGalois
      (fun x => eulerTrace C X ell action
        (VirtualDiagonalCentralizer.normalProductInclusion N H x)) hComparison
  obtain ⟨Z, cZ, fZ, alpha, _, _, _, _, _, _, haction, P, _, hfield⟩ :=
    E6ProperLeviSkewMatchedR43.exists_matched_from_signed_contraction
      hp C hInt X ell N H hcover hproper hC action hdiag (s + d)
      chi theta hinv hinvLower hfields hcontract hBrauer
  letI : CommGroup Z := cZ
  letI : Finite Z := fZ
  let Q : CyclotomicMatchedPairRealization N chi.realization (conjugationImage N) := {
    ambient := Extension N alpha
    normal := normal N alpha
    lower := lower N alpha H
    normalEquiv := (normalEquiv N alpha).symm
    actionGroup := conjugationImage (normal N alpha)
    pair := P
    action_image := haction
  }
  exact ⟨theta, htheta, hsigned, Q, hfield⟩

end Feit.E6ProperLeviSeriesMatchedR43
