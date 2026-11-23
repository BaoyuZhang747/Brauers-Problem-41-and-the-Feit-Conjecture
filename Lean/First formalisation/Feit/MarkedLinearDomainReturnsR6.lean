import Feit.MarkedLinearPacketReturnsR6
import Feit.MarkedLinearAmbientDomainR6
import Feit.MarkedLinearCanonicalDomainReturnsR6
import Feit.MarkedLinearStandardActionProjectionR6
import Feit.FiniteFieldAutomorphismExtensionR6

/-! The SAME concrete standard action and SAME determinant line give
equivalent returns on the original block-coordinate character and its
actual marked Levi character. No domain covariance or return premise is
supplied. Both coefficient and coefficient-times-corrected-graph cases
are proved; the original middle rank may be zero. -/

noncomputable section
set_option quotPrecheck false
namespace Feit.MarkedLinearDomainReturnsR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearStandardProjectionR6
open MarkedLinearLeviCharactersR6 MarkedLinearLeviActionFactorsR6 MarkedLinearLeviDomainR6
open MarkedLinearPacketReturnsR6 MarkedLinearAmbientDomainR6 MarkedLinearCanonicalDomainReturnsR6
open GreenAllRankCharactersR6 GreenAllRankActionsR6 GreenAllRankDomainR6
open MatrixGraphFrobeniusR3 MatrixPrimaryDomainR6

private theorem pullback_injective {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    Function.Injective (VirtualFiberProduct.pullbackIrr e) := by
  intro rho tau he
  apply Irr.ext
  intro b
  obtain ⟨a,rfl⟩ := e.surjective b
  simpa only [VirtualFiberProduct.pullbackIrr_apply] using
    congrArg (fun chi : Irr A => chi a) he

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "balance" => Eq.symm (rank_balance L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam hdom)
local notation "rho" => ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom
local notation "chiL" => leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom
local notation "o" => MarkedLowerDualLabelsR6.Linear.outside F L p psi n Lambda mu lam hdom
local notation "m" => MarkedLowerDualLabelsR6.Linear.middle F L p psi n Lambda mu lam hdom

private theorem source_domain (a : MulAut Lˣ) (hc : Commute (scalarFrobenius F L) a)
    (lab : LinearScalarLabels F L n) :
    linearLabelsEquiv F L p psi n
      (SourceScalarDomainLabelsR6.scalarLabelDomain (scalarFrobenius F L) a hc (commonLevel n) n lab) =
      FiniteTorusDomainLabelsR6.labelsEquiv (scalarFrobenius F L) a hc (commonLevel n) n
        (linearLabelsEquiv F L p psi n lab) :=
  SourceScalarDomainLabelsR6.labelsEquiv_domain (scalarFrobenius F L) a hc (commonLevel n)
    F p psi (Nat.card F:ℤ) (ActualSourceScalarLabelsR5.linear_power F L)
    (ActualSourceScalarLabelsR5.linear_cast_zero F L) (commonLevel_pos n) n lab

include hsep

theorem coefficients_twist_iff (tau : F ≃+* F) (sigma : L ≃+* L)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x))
    (ell : Characters (scalarFrobenius F L) 1 ℂ) :
    Irr.automorphism (coefficients tau) rho =
      (rho).twist (DeterminantTorusCharactersR5.linearLine F L (Index l v) ell) ↔
    Irr.automorphism (coefficientLevi F l v tau) chiL =
      (chiL).twist (leviLine F L l v ell) := by
  obtain ⟨c,rfl⟩ := (linearPairing F L p psi 1 Nat.one_pos).surjective ell
  change Irr.automorphism (coefficients tau)
      (VirtualFiberProduct.pullbackIrr (ambientEquiv F l v n balance)
        (linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n lam))) = _ ↔
    Irr.automorphism (coefficientLevi F l v tau) (canonical F L l v h hb hJordan hGL o m) = _
  rw [← pullback_coefficients,← linearFull_coefficients h hb hJordan hGL F L n tau sigma hs,
    ← ambient_twist,← canonical_coefficients F l v L h hb hJordan hGL tau sigma hs]
  rw [(pullback_injective (ambientEquiv F l v n balance)).eq_iff,
    (linearFull_injective h hb hJordan hGL F L hsep n).eq_iff,
    levi_domain_scalar_iff h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom]
  change FiniteTorusDomainLabelsR6.labelsEquiv _ _ _ _ _ _ = _ ↔ _
  rw [← source_domain F L p psi n,← linearLabelsEquiv_scalar]
  exact (linearLabelsEquiv F L p psi n).injective.eq_iff

theorem coefficients_graph_twist_iff (tau : F ≃+* F) (sigma : L ≃+* L)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x))
    (ell : Characters (scalarFrobenius F L) 1 ℂ) :
    Irr.automorphism (coefficients tau * MarkedLinearGraphAutomorphismR6.graph F l v) rho =
      (rho).twist (DeterminantTorusCharactersR5.linearLine F L (Index l v) ell) ↔
    Irr.automorphism (coefficientLevi F l v tau * graphLevi F l v) chiL =
      (chiL).twist (leviLine F L l v ell) := by
  obtain ⟨c,rfl⟩ := (linearPairing F L p psi 1 Nat.one_pos).surjective ell
  rw [Irr.automorphism_mul,Irr.automorphism_mul]
  change Irr.automorphism (coefficients tau)
      (Irr.automorphism (MarkedLinearGraphAutomorphismR6.graph F l v)
        (VirtualFiberProduct.pullbackIrr (ambientEquiv F l v n balance)
          (linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n lam)))) = _ ↔
    Irr.automorphism (coefficientLevi F l v tau)
      (Irr.automorphism (graphLevi F l v) (canonical F L l v h hb hJordan hGL o m)) = _
  rw [← pullback_graph,← linearFull_inverseTranspose,← pullback_coefficients,
    ← linearFull_coefficients h hb hJordan hGL F L n tau sigma hs,
    ← ambient_twist,← canonical_graph,← canonical_coefficients F l v L h hb hJordan hGL tau sigma hs]
  rw [(pullback_injective (ambientEquiv F l v n balance)).eq_iff,
    (linearFull_injective h hb hJordan hGL F L hsep n).eq_iff,
    levi_domain_domain_scalar_iff h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom]
  change FiniteTorusDomainLabelsR6.labelsEquiv _ _ _ _ _
    (FiniteTorusDomainLabelsR6.labelsEquiv _ _ _ _ _ _) = _ ↔ _
  rw [← source_domain F L p psi n,← source_domain F L p psi n,
    ← linearLabelsEquiv_scalar]
  exact (linearLabelsEquiv F L p psi n).injective.eq_iff

theorem standard_twist_iff (s : MarkedLinearStandardActionsR6.standardActions F l v)
    (ell : Characters (scalarFrobenius F L) 1 ℂ) :
    Irr.automorphism s.val rho =
      (rho).twist (DeterminantTorusCharactersR5.linearLine F L (Index l v) ell) ↔
    Irr.automorphism (MarkedLinearStandardActionProjectionR6.leviAction F l v s) chiL =
      (chiL).twist (leviLine F L l v ell) := by
  obtain ⟨tau,hs|hs⟩ := s.property
  · obtain ⟨sigma,hSigma⟩ := FiniteFieldAutomorphismExtensionR6.exists_extension F L (algebraMap F L) tau
    have hL : MarkedLinearStandardActionProjectionR6.leviAction F l v s = coefficientLevi F l v tau := by
      apply MulEquiv.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun a : MulAut (ambient F l v) => a x.val) hs
    rw [hs,hL]
    exact coefficients_twist_iff h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom tau sigma hSigma ell
  · obtain ⟨sigma,hSigma⟩ := FiniteFieldAutomorphismExtensionR6.exists_extension F L (algebraMap F L) tau
    have hL : MarkedLinearStandardActionProjectionR6.leviAction F l v s = coefficientLevi F l v tau * graphLevi F l v := by
      apply MulEquiv.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun a : MulAut (ambient F l v) => a x.val) hs
    rw [hs,hL]
    exact coefficients_graph_twist_iff h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom tau sigma hSigma ell

end Feit.MarkedLinearDomainReturnsR6
