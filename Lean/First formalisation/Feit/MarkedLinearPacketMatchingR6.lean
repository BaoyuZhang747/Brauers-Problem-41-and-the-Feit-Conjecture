import Feit.OrdinaryParabolicPacketMatchingR6
import Feit.MarkedLinearInflationPacketsR6
import Feit.ModularCyclicCliffordClassification

/-! The actual marked GL parabolic specialization. Determinant kernels,
cyclic quotients, the product cover and inflation projection are derived
from the literal matrices. Source Harish--Chandra all-twist coefficients,
equal selftwist counts and coefficient-return reconstruction remain OPEN. -/

noncomputable section
open scoped Classical
namespace Feit.MarkedLinearPacketMatchingR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicProjectionR6
open MarkedLinearInflationPacketsR6 OrdinaryCyclicPacketSumR6
open OrdinaryInductionPacketTotalR6

variable (K : Type) [Field K] [Finite K] (l v : ℕ)

abbrev special : Subgroup (ambient K l v) := Matrix.GeneralLinearGroup.det.ker

local instance finiteAmbient : Fintype (ambient K l v) := Fintype.ofFinite _

theorem ambient_quotient_cyclic : IsCyclic (ambient K l v ⧸ special K l v) := by
  let e := QuotientGroup.quotientKerEquivRange
    (Matrix.GeneralLinearGroup.det : ambient K l v →* Kˣ)
  exact isCyclic_of_injective e.toMonoidHom e.injective

attribute [local instance] ambient_quotient_cyclic

theorem parabolic_quotient_cyclic :
    IsCyclic (parabolic K l v ⧸ parabolicSpecial K l v) :=
  ModularCyclicCliffordClassification.intermediate_quotient_cyclic
    (special K l v) (parabolic K l v)

theorem levi_quotient_cyclic : IsCyclic (levi K l v ⧸ leviSpecial K l v) :=
  ModularCyclicCliffordClassification.intermediate_quotient_cyclic
    (special K l v) (levi K l v)

attribute [local instance] parabolic_quotient_cyclic levi_quotient_cyclic

local instance finiteQuotientLines : Fintype (ambient K l v ⧸ special K l v →* ℂˣ) :=
  Fintype.ofFinite _

theorem product_cover (hl : 0 < l) (g : ambient K l v) :
    ∃ n : special K l v, ∃ p : parabolic K l v, g = (n : ambient K l v) * p.val := by
  obtain ⟨s, p, he⟩ :=
    MarkedLinearParabolicDeterminantR6.exists_specialLinear_parabolic_factor K l v hl g
  exact ⟨⟨Matrix.SpecialLinearGroup.toGL s,
    GeneralLinearDeterminantQuotientR3.determinant_toGL K (Index l v) s⟩, p, he⟩

theorem exists_matched (hl : 0 < l)
    (rho : Irr (ambient K l v)) (psi : Irr (levi K l v))
    (hself : Nat.card {ell : ambient K l v ⧸ special K l v →* ℂˣ //
      rho.twist (ell.comp (QuotientGroup.mk' (special K l v))) = rho} =
      Nat.card {ell : levi K l v ⧸ leviSpecial K l v →* ℂˣ //
        psi.twist (ell.comp (QuotientGroup.mk' (leviSpecial K l v))) = psi})
    (htwist : ∀ ell : ambient K l v ⧸ special K l v →* ℂˣ,
      characterInnerProduct (rho.twist (ell.comp (QuotientGroup.mk' (special K l v))) :
        ambient K l v → ℂ)
        (inducedCharacterFunction (parabolic K l v) (fun p => psi (leviProjection K l v p))) =
          if rho.twist (ell.comp (QuotientGroup.mk' (special K l v))) = rho then 1 else 0)
    (hG : BrauerRealisationInput (ambient K l v))
    (hP : BrauerRealisationInput (parabolic K l v))
    (hN : BrauerRealisationInput (special K l v))
    (hC : BrauerRealisationInput (parabolicSpecial K l v))
    (hL : BrauerRealisationInput (levi K l v))
    (hreturns : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∃ ell : ambient K l v ⧸ special K l v →* ℂˣ,
        Irr.galoisConjugate hG sigma rho =
          rho.twist (ell.comp (QuotientGroup.mk' (special K l v)))) ↔
      (∃ ell : levi K l v ⧸ leviSpecial K l v →* ℂˣ,
        Irr.galoisConjugate hL sigma psi =
          psi.twist (ell.comp (QuotientGroup.mk' (leviSpecial K l v)))))
    (chi : Packet (special K l v) rho) :
    ∃ beta : Packet (leviSpecial K l v) psi,
      characterInnerProduct (chi.val : special K l v → ℂ)
        (inducedCharacterFunction ((parabolic K l v).subgroupOf (special K l v))
          (fun u => beta.val (specialProjection K l v
            (intersectionEquiv (parabolic K l v) (special K l v) u)))) = 1 ∧
      chi.val.field = beta.val.field := by
  let e := OrdinaryParabolicPacketMatchingR6.matching
    (parabolic K l v) (special K l v) (leviSpecial K l v)
    (leviProjection K l v) (leviProjection_surjective K l v)
    (specialProjection K l v) (specialProjection_surjective K l v)
    (specialProjection_square K l v) rho psi (product_cover K l v hl) hself htwist
  refine ⟨e chi, ?_, ?_⟩
  · exact OrdinaryParabolicPacketMatchingR6.matching_pairing_one
      (parabolic K l v) (special K l v) (leviSpecial K l v)
      (leviProjection K l v) (leviProjection_surjective K l v)
      (specialProjection K l v) (specialProjection_surjective K l v)
      (specialProjection_square K l v) rho psi (product_cover K l v hl) hself htwist chi
  · exact OrdinaryParabolicPacketMatchingR6.matching_field_eq
      (parabolic K l v) (special K l v) (leviSpecial K l v)
      (leviProjection K l v) (leviProjection_surjective K l v)
      (specialProjection K l v) (specialProjection_surjective K l v)
      (specialProjection_square K l v) rho psi (product_cover K l v hl) hself htwist
      hG hP hN hC hL hreturns chi

end Feit.MarkedLinearPacketMatchingR6
