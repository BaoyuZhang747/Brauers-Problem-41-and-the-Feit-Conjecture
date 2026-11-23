import Feit.TypeA4PairFixedPointCentralizerR22
import Feit.TypeA4PairCorrectedFixedFiniteR22

/-! The SAME corrected fixed group and its point centralizer are finite.
The final conclusion keeps the original n, restricted automorphism, point
and value-preserving centralizer equivalence. No recognition or properness
of the fixed centralizer is asserted. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairFinitePointCentralizerR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairMatrixPointCentralizerR22 TypeA4PairPointCentralizerFrobeniusR22
open TypeA4PairFixedPointCentralizerR22

attribute [local instance] rootFintype

variable (k : Type*) [Field k] (p : ℕ) [hpprime : Fact p.Prime] [CharP k p] [PerfectRing k p]

include hpprime

theorem finite_fixedRootGroup (n : ℕ) : Finite (fixedRootGroup k p n) :=
  TypeA4PairCorrectedFixedFiniteR22.finite_correctedFixed k p n

variable {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)

theorem finite_centralizerInFixedRootGroup (n : ℕ)
    (hD : correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
      matrixPointInRootGroup k hζ) :
    Finite (centralizerInFixedRootGroup k p n hζ hD) := by
  letI : Finite (fixedRootGroup k p n) := finite_fixedRootGroup k p n
  infer_instance

theorem finite_fixedCentralizer (n : ℕ)
    (hD : correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
      matrixPointInRootGroup k hζ)
    (F : MulAut (pointCentralizer hζ))
    (hF : ∀ u : pointCentralizer hζ,
      (F u).val = correctedRootFrobenius k p n u.val) :
    Finite (fixedCentralizer k hζ F) := by
  letI : Finite (centralizerInFixedRootGroup k p n hζ hD) :=
    finite_centralizerInFixedRootGroup k p hζ n hD
  exact Finite.of_injective (fixedCentralizerEquiv k p n hζ hD F hF)
    (fixedCentralizerEquiv k p n hζ hD F hF).injective

def FiniteCentralizerConclusion : Prop :=
  ∃ n : ℕ, (n = 1 ∨ n = 3) ∧
    coefficientAut k (iterateFrobeniusEquiv k p 1) (positiveLiftInRootGroup k ^ n) =
      positiveLiftInRootGroup k ^ n ∧
    Finite (fixedRootGroup k p n) ∧
    ∃ hD : correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
        matrixPointInRootGroup k hζ,
    ∃ F : MulAut (pointCentralizer hζ),
      (∀ u : pointCentralizer hζ,
        (F u).val = correctedRootFrobenius k p n u.val) ∧
      Finite (fixedCentralizer k hζ F) ∧
      Finite (centralizerInFixedRootGroup k p n hζ hD) ∧
      ∃ e : fixedCentralizer k hζ F ≃* centralizerInFixedRootGroup k p n hζ hD,
        (∀ u, (e u).val.val = u.val.val) ∧
        ∃ s : fixedCentralizer k hζ F,
          s.val = pointInCentralizer k hζ ∧
          (e s).val = pointInFixedRootGroup k p n hζ hD ∧
          orderOf s = 5 ∧ orderOf (e s) = 5

theorem finiteCentralizerConclusion (hp : orderOf (p : ZMod 5) = 4) :
    FiniteCentralizerConclusion k p hζ := by
  obtain ⟨n, hn, hcoeff, hD, F, hF, e, he, s, hs, hes, horder, heorder⟩ :=
    exists_fixedPointCentralizer k p hζ hp
  exact ⟨n, hn, hcoeff, finite_fixedRootGroup k p n, hD, F, hF,
    finite_fixedCentralizer k p hζ n hD F hF,
    finite_centralizerInFixedRootGroup k p hζ n hD,
    e, he, s, hs, hes, horder, heorder⟩

end Feit.TypeA4PairFinitePointCentralizerR22
