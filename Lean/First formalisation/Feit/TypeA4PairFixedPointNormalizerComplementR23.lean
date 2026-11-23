import Feit.OrderFiveNormalizerComplementR23
import Feit.TypeA4PairFixedPointNormalizerR23
import Feit.TypeA4PairPositiveLiftUnitOrderR23

/-! The SAME positive word complements the full centralizer of the SAME
order-five point in its normalizer. The action remains literal conjugation. -/
noncomputable section
namespace Feit.TypeA4PairFixedPointNormalizerComplementR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairFixedPointCentralizerR22
open TypeA4PairFixedCentralizerProperR22 TypeA4PairFinitePointCentralizerR22
open TypeA4PairPositiveLiftMatrixPointR21 TypeA4PairPositiveLiftUnitOrderR23
open OrderFiveNormalizerComplementR23

attribute [local instance] rootFintype

variable (k : Type*) [Field k] (p : ℕ) [hpprime : Fact p.Prime]
variable [CharP k p] [PerfectRing k p] {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)

include hpprime

theorem normalizer_complement (n : ℕ)
    (hD : correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
      matrixPointInRootGroup k hζ) :
    let s := pointInFixedRootGroup k p n hζ hD
    ∃ v : pointNormalizer s, (v : fixedRootGroup k p n) =
        (positiveLiftInFixedRootGroup k p n)⁻¹ ∧ orderOf v = 4 ∧
      (pointCentralizer s).IsComplement' (Subgroup.zpowers v) ∧
      ∃ e : (pointCentralizer s) ⋊[centralizerAction s (Subgroup.zpowers v)]
          (Subgroup.zpowers v) ≃* pointNormalizer s,
        (∀ x, e x = (x.left : pointNormalizer s) * (x.right : pointNormalizer s)) ∧
        (Subgroup.zpowers s).normalizerMonoidHom v ⟨s, Subgroup.mem_zpowers s⟩ =
          (⟨s, Subgroup.mem_zpowers s⟩ : Subgroup.zpowers s) ^ 2 := by
  letI : Finite (fixedRootGroup k p n) := finite_fixedRootGroup k p n
  let s := pointInFixedRootGroup k p n hζ hD
  let u := positiveLiftInFixedRootGroup k p n
  have hs : orderOf s = 5 :=
    (Subgroup.orderOf_coe s).symm.trans (matrixPointInRootGroup_order k hζ)
  have hu : orderOf u = 4 := by
    rw [← Subgroup.orderOf_coe u, ← Subgroup.orderOf_coe (u : rootGenerated k)]
    exact positiveLiftUnit_order hζ
  have hc : u⁻¹ * s * u = s ^ 2 := by
    apply Subtype.ext
    apply Subtype.ext
    exact positiveLiftUnit_inv_matrixPoint hζ
  exact OrderFiveNormalizerComplementR23.normalizer_complement s u hs hu hc

theorem exists_normalizer_complement (hp : orderOf (p : ZMod 5) = 4) :
    ∃ n : ℕ, (n = 1 ∨ n = 3) ∧
      coefficientAut k (iterateFrobeniusEquiv k p 1) (positiveLiftInRootGroup k ^ n) =
        positiveLiftInRootGroup k ^ n ∧ Finite (fixedRootGroup k p n) ∧
      ∃ hD : correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
          matrixPointInRootGroup k hζ,
        let s := pointInFixedRootGroup k p n hζ hD
        ∃ v : pointNormalizer s, (v : fixedRootGroup k p n) =
            (positiveLiftInFixedRootGroup k p n)⁻¹ ∧ orderOf v = 4 ∧
          (pointCentralizer s).IsComplement' (Subgroup.zpowers v) ∧
          ∃ e : (pointCentralizer s) ⋊[centralizerAction s (Subgroup.zpowers v)]
              (Subgroup.zpowers v) ≃* pointNormalizer s,
            (∀ x, e x = (x.left : pointNormalizer s) * (x.right : pointNormalizer s)) ∧
            (Subgroup.zpowers s).normalizerMonoidHom v ⟨s, Subgroup.mem_zpowers s⟩ =
              (⟨s, Subgroup.mem_zpowers s⟩ : Subgroup.zpowers s) ^ 2 := by
  obtain ⟨n, hn, hcoeff, hD⟩ := exists_correctedRootFrobenius_fixed k p hζ hp
  exact ⟨n, hn, hcoeff, finite_fixedRootGroup k p n, hD,
    normalizer_complement k p hζ n hD⟩

end Feit.TypeA4PairFixedPointNormalizerComplementR23
