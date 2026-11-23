import Feit.OrderFiveNormalizerR23
import Feit.TypeA4PairFixedCentralizerProperR22
import Feit.TypeA4PairPositiveFourthCertificateR22

/-! The actual positive word in the SAME corrected fixed group induces
all automorphisms of the original order-five cyclic subgroup. Its point
centralizer has index four in that cyclic subgroup's normalizer. This is
not a claim that the normalizer itself has order twenty. -/
noncomputable section
namespace Feit.TypeA4PairFixedPointNormalizerR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairFixedPointCentralizerR22
open TypeA4PairFixedCentralizerProperR22 TypeA4PairFinitePointCentralizerR22
open TypeA4PairPositiveLiftMatrixPointR21 TypeA4PairPositiveFourthCertificateR22

attribute [local instance] rootFintype

variable (k : Type*) [Field k] (p : ℕ) [hpprime : Fact p.Prime]
variable [CharP k p] [PerfectRing k p] {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)

include hpprime

theorem normalizer_action_index (n : ℕ)
    (hD : correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
      matrixPointInRootGroup k hζ) :
    Function.Surjective
      (Subgroup.zpowers (pointInFixedRootGroup k p n hζ hD)).normalizerMonoidHom ∧
    ((centralizerInFixedRootGroup k p n hζ hD).subgroupOf
      (Subgroup.normalizer (Subgroup.zpowers (pointInFixedRootGroup k p n hζ hD) :
        Set (fixedRootGroup k p n)))).index = 4 := by
  letI : Finite (fixedRootGroup k p n) := finite_fixedRootGroup k p n
  let s := pointInFixedRootGroup k p n hζ hD
  let u := positiveLiftInFixedRootGroup k p n
  have hs : orderOf s = 5 := by
    exact (Subgroup.orderOf_coe s).symm.trans (matrixPointInRootGroup_order k hζ)
  have hu : u ^ 4 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    exact positiveLiftUnit_pow_four k
  have hc : u⁻¹ * s * u = s ^ 2 := by
    apply Subtype.ext
    apply Subtype.ext
    exact positiveLiftUnit_inv_matrixPoint hζ
  exact OrderFiveNormalizerR23.normalizer_surjective_index s u hs hu hc

theorem exists_normalizer_action_index (hp : orderOf (p : ZMod 5) = 4) :
    ∃ n : ℕ, (n = 1 ∨ n = 3) ∧
      coefficientAut k (iterateFrobeniusEquiv k p 1) (positiveLiftInRootGroup k ^ n) =
        positiveLiftInRootGroup k ^ n ∧
      Finite (fixedRootGroup k p n) ∧
      ∃ hD : correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
          matrixPointInRootGroup k hζ,
        Function.Surjective
          (Subgroup.zpowers (pointInFixedRootGroup k p n hζ hD)).normalizerMonoidHom ∧
        ((centralizerInFixedRootGroup k p n hζ hD).subgroupOf
          (Subgroup.normalizer (Subgroup.zpowers (pointInFixedRootGroup k p n hζ hD) :
            Set (fixedRootGroup k p n)))).index = 4 := by
  obtain ⟨n, hn, hcoeff, hD⟩ := exists_correctedRootFrobenius_fixed k p hζ hp
  exact ⟨n, hn, hcoeff, finite_fixedRootGroup k p n, hD,
    normalizer_action_index k p hζ n hD⟩

end Feit.TypeA4PairFixedPointNormalizerR23
