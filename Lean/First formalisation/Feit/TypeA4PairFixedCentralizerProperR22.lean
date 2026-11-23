import Feit.TypeA4PairAlgebraicClosureCentralizerR22
import Feit.TypeA4PairPositiveLiftMatrixPointR21

/-! The SAME positive-lift word is fixed by the corrected Frobenius for
every n, but does not commute with the original order-five point. It is
therefore a literal witness that the point centralizer inside the corrected
fixed group is proper. No ambient-properness inference, root-orbit premise
or finite E8 recognition is used. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairFixedCentralizerProperR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairFixedPointCentralizerR22 TypeA4PairFinitePointCentralizerR22
open TypeA4PairAlgebraicClosureCentralizerR22 TypeA4PairPositiveLiftMatrixPointR21

attribute [local instance] rootFintype

variable (k : Type*) [Field k] (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem correctedRootFrobenius_positiveLift (n : ℕ) :
    correctedRootFrobenius k p n (positiveLiftInRootGroup k) =
      positiveLiftInRootGroup k := by
  simp only [correctedRootFrobenius, MulEquiv.trans_apply, MulAut.conj_apply,
    inv_inv, coefficientAut_positiveLift]
  exact (Commute.pow_self (positiveLiftInRootGroup k) n).inv_mul_cancel

def positiveLiftInFixedRootGroup (n : ℕ) : fixedRootGroup k p n :=
  ⟨positiveLiftInRootGroup k, correctedRootFrobenius_positiveLift k p n⟩

variable {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)

theorem matrixPoint_not_commute_positiveLift :
    ¬ Commute (matrixPointInRootGroup k hζ) (positiveLiftInRootGroup k) := by
  intro h
  have hconj : (positiveLiftInRootGroup k)⁻¹ * matrixPointInRootGroup k hζ *
      positiveLiftInRootGroup k = matrixPointInRootGroup k hζ ^ 2 := by
    apply Subtype.ext
    exact positiveLiftUnit_inv_matrixPoint hζ
  have hsquare : matrixPointInRootGroup k hζ ^ 2 = matrixPointInRootGroup k hζ :=
    hconj.symm.trans h.symm.inv_mul_cancel
  have hone : matrixPointInRootGroup k hζ = 1 := by
    apply mul_left_cancel (a := matrixPointInRootGroup k hζ)
    simpa only [pow_two, mul_one] using hsquare
  have horder := matrixPointInRootGroup_order k hζ
  rw [hone, orderOf_one] at horder
  exact (by decide : (1 : ℕ) ≠ 5) horder

theorem positiveLift_not_mem_centralizer (n : ℕ)
    (hD : correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
      matrixPointInRootGroup k hζ) :
    positiveLiftInFixedRootGroup k p n ∉ centralizerInFixedRootGroup k p n hζ hD := by
  intro hu
  have h := hu (pointInFixedRootGroup k p n hζ hD) rfl
  apply matrixPoint_not_commute_positiveLift k hζ
  exact congrArg (fun v : fixedRootGroup k p n => v.val) h

theorem centralizerInFixedRootGroup_ne_top (n : ℕ)
    (hD : correctedRootFrobenius k p n (matrixPointInRootGroup k hζ) =
      matrixPointInRootGroup k hζ) :
    centralizerInFixedRootGroup k p n hζ hD ≠ ⊤ := by
  intro htop
  apply positiveLift_not_mem_centralizer k p hζ n hD
  rw [htop]
  trivial

theorem exists_finite_proper_orderFive_centralizer (p : ℕ) [Fact p.Prime]
    (hp : orderOf (p : ZMod 5) = 4) :
    ∃ ζ : (AlgebraicClosure (ZMod p))ˣ, ∃ hζ : IsPrimitiveRoot ζ 5,
      FiniteCentralizerConclusion (AlgebraicClosure (ZMod p)) p hζ ∧
      ∀ n (hD : correctedRootFrobenius (AlgebraicClosure (ZMod p)) p n
          (matrixPointInRootGroup (AlgebraicClosure (ZMod p)) hζ) =
        matrixPointInRootGroup (AlgebraicClosure (ZMod p)) hζ),
        centralizerInFixedRootGroup (AlgebraicClosure (ZMod p)) p n hζ hD ≠ ⊤ := by
  obtain ⟨ζ, hζ, hC⟩ := exists_finite_orderFive_centralizer p hp
  exact ⟨ζ, hζ, hC, fun n hD =>
    centralizerInFixedRootGroup_ne_top (AlgebraicClosure (ZMod p)) p hζ n hD⟩

end Feit.TypeA4PairFixedCentralizerProperR22
