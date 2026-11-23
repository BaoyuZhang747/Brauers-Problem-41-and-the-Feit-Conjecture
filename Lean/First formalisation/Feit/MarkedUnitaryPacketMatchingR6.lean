import Feit.OrdinaryParabolicPacketMatchingR6
import Feit.MarkedUnitaryInternalParabolicR6

/-! Actual marked GU parabolic specialization, in the original hyperbolic
coordinates. The determinant-one subgroups, projection, cyclic quotients and
product cover are proved geometry. The source all-twist coefficients and
marked reconstruction remain explicit OPEN obligations. -/

noncomputable section
open scoped Classical
namespace Feit.MarkedUnitaryPacketMatchingR6
open MarkedUnitaryHyperbolicFormR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryDeterminantR6 MarkedUnitaryInternalParabolicR6
open OrdinaryCyclicPacketSumR6 OrdinaryInductionPacketTotalR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ)

local instance finiteAmbient : Fintype (hyperbolicGU F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact Fintype.ofFinite _

local instance finiteLevi : Finite (unitaryLevi F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance finiteQuotientLines :
    Fintype (hyperbolicGU F K hquad l v ⧸ special F K hquad l v →* ℂˣ) := Fintype.ofFinite _

theorem exists_matched (hl : 0 < l)
    (rho : Irr (hyperbolicGU F K hquad l v)) (psi : Irr (unitaryLevi F K hquad l v))
    (hself : Nat.card {ell : hyperbolicGU F K hquad l v ⧸ special F K hquad l v →* ℂˣ //
      rho.twist (ell.comp (QuotientGroup.mk' (special F K hquad l v))) = rho} =
      Nat.card {ell : unitaryLevi F K hquad l v ⧸ leviSpecial F K hquad l v →* ℂˣ //
        psi.twist (ell.comp (QuotientGroup.mk' (leviSpecial F K hquad l v))) = psi})
    (htwist : ∀ ell : hyperbolicGU F K hquad l v ⧸ special F K hquad l v →* ℂˣ,
      characterInnerProduct (rho.twist (ell.comp (QuotientGroup.mk' (special F K hquad l v))) :
        hyperbolicGU F K hquad l v → ℂ)
        (inducedCharacterFunction (parabolic F K hquad l v)
          (fun p => psi (projection F K hquad l v p))) =
          if rho.twist (ell.comp (QuotientGroup.mk' (special F K hquad l v))) = rho then 1 else 0)
    (hG : BrauerRealisationInput (hyperbolicGU F K hquad l v))
    (hP : BrauerRealisationInput (parabolic F K hquad l v))
    (hN : BrauerRealisationInput (special F K hquad l v))
    (hC : BrauerRealisationInput
      ((special F K hquad l v).subgroupOf (parabolic F K hquad l v)))
    (hL : BrauerRealisationInput (unitaryLevi F K hquad l v))
    (hreturns : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∃ ell : hyperbolicGU F K hquad l v ⧸ special F K hquad l v →* ℂˣ,
        Irr.galoisConjugate hG sigma rho =
          rho.twist (ell.comp (QuotientGroup.mk' (special F K hquad l v)))) ↔
      (∃ ell : unitaryLevi F K hquad l v ⧸ leviSpecial F K hquad l v →* ℂˣ,
        Irr.galoisConjugate hL sigma psi =
          psi.twist (ell.comp (QuotientGroup.mk' (leviSpecial F K hquad l v)))))
    (chi : Packet (special F K hquad l v) rho) :
    ∃ beta : Packet (leviSpecial F K hquad l v) psi,
      characterInnerProduct (chi.val : special F K hquad l v → ℂ)
        (inducedCharacterFunction
          ((parabolic F K hquad l v).subgroupOf (special F K hquad l v))
          (fun u => beta.val (lowerProjection F K hquad l v
            (intersectionEquiv (parabolic F K hquad l v) (special F K hquad l v) u)))) = 1 ∧
      chi.val.field = beta.val.field := by
  letI := ambient_quotient_isCyclic F K hquad l v hl
  letI := parabolic_quotient_isCyclic F K hquad l v hl
  letI := MarkedUnitaryDeterminantSurjectionR6.quotient_isCyclic F K hquad l v hl
  let e := OrdinaryParabolicPacketMatchingR6.matching
    (parabolic F K hquad l v) (special F K hquad l v) (leviSpecial F K hquad l v)
    (projection F K hquad l v) (projection_surjective F K hquad l v)
    (lowerProjection F K hquad l v) (lowerProjection_surjective F K hquad l v)
    (lowerProjection_square F K hquad l v) rho psi (cover F K hquad l v hl) hself htwist
  refine ⟨e chi, ?_, ?_⟩
  · exact OrdinaryParabolicPacketMatchingR6.matching_pairing_one
      (parabolic F K hquad l v) (special F K hquad l v) (leviSpecial F K hquad l v)
      (projection F K hquad l v) (projection_surjective F K hquad l v)
      (lowerProjection F K hquad l v) (lowerProjection_surjective F K hquad l v)
      (lowerProjection_square F K hquad l v) rho psi (cover F K hquad l v hl) hself htwist chi
  · exact OrdinaryParabolicPacketMatchingR6.matching_field_eq
      (parabolic F K hquad l v) (special F K hquad l v) (leviSpecial F K hquad l v)
      (projection F K hquad l v) (projection_surjective F K hquad l v)
      (lowerProjection F K hquad l v) (lowerProjection_surjective F K hquad l v)
      (lowerProjection_square F K hquad l v) rho psi (cover F K hquad l v hl) hself htwist
      hG hP hN hC hL hreturns chi

end Feit.MarkedUnitaryPacketMatchingR6
