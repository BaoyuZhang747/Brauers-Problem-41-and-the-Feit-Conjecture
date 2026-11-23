import Feit.TypeA4PairWeylPairLongestR25
import Feit.TypeA4PairTorusWeylSurjectionR23
import Feit.InvolutionParabolicDiamondR18
import Feit.InvolutionWordEvaluationR17

/-! The actual matrix torus quotient is the original integral Weyl group.
The proof uses forward word products throughout; the chronological matrix
word convention is not silently substituted for this convention. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairTorusWeylEquivalenceR25
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairActualWeylR21 TypeA4PairSimpleRootGeometryR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairTorusWeylSubgroupR23
open TypeA4PairTorusWeylQuotientR23 TypeA4PairTorusWeylSurjectionR23
open TypeA4PairWeylMinimumLengthR23 TypeA4PairWeylReducedSublistR23
open TypeA4PairWeylPairLongestR25 InvolutionWordLengthR17 ReducedWordEvaluationR17

attribute [local instance] rootFintype matrixTorus_normal_in_matrixN

variable (k : Type*) [CommRing k] [Nontrivial k]

theorem simpleClass_alternating (i j : Fin 8) (hij : i ≠ j) :
    eval (simpleClass k) (CoxeterSystem.alternatingWord i j (pairLength i j)) =
      eval (simpleClass k) (CoxeterSystem.alternatingWord j i (pairLength i j)) := by
  rcases simple_pairing_cases i j hij with hc | hc
  · simpa [pairLength, hij, hc, eval, CoxeterSystem.alternatingWord] using
      simpleClass_commute k i j hc
  · have hc0 : pairingHom (basisRoot i).val (basisRoot j).val ≠ 0 := by omega
    simpa [pairLength, hij, hc0, eval, CoxeterSystem.alternatingWord, mul_assoc] using
      (simpleClass_braid k i j hc).symm

theorem simpleClass_diamond :
    BraidPrefixDiamond simpleWeyl simple_square (simpleClass k) :=
  InvolutionParabolicDiamondR18.braidPrefixDiamond simpleWeyl simple_square
    (simpleClass k) exists_reduced_sublist pairLength pair_two_descents
    (simpleClass_alternating k)

theorem simpleClass_eval_eq (a b : List (Fin 8))
    (he : wordElement simpleWeyl a = wordElement simpleWeyl b) :
    eval (simpleClass k) a = eval (simpleClass k) b := by
  apply InvolutionWordEvaluationR17.eval_eq_of_wordElement_eq simpleWeyl simple_square
    (simpleClass k) (fun i => by simpa only [pow_two] using simpleClass_sq k i)
    (simpleClass_diamond k) length_simple_mul_dichotomy a b he

theorem exists_simpleClass_eval (q : TorusQuotient k) :
    ∃ a : List (Fin 8), eval (simpleClass k) a = q := by
  have hq : q ∈ generated (simpleClass k) := by
    change q ∈ Subgroup.closure (Set.range (simpleClass k))
    rw [simpleClass_generates]
    exact Subgroup.mem_top q
  obtain ⟨a, ha⟩ := exists_word (simpleClass k)
    (fun i => by simpa only [pow_two] using simpleClass_sq k i) ⟨q, hq⟩
  exact ⟨a, congrArg Subtype.val ha⟩

theorem quotientToWeyl_eval (a : List (Fin 8)) :
    quotientToWeyl k (eval (simpleClass k) a) = wordProd simpleWeyl a := by
  induction a with
  | nil => exact map_one (quotientToWeyl k)
  | cons i a ih =>
    change quotientToWeyl k (simpleClass k i * eval (simpleClass k) a) =
      simpleWeyl i * wordProd simpleWeyl a
    rw [map_mul, quotientToWeyl_simple, ih]

theorem quotientToWeyl_injective : Function.Injective (quotientToWeyl k) := by
  intro q r h
  obtain ⟨a, ha⟩ := exists_simpleClass_eval k q
  obtain ⟨b, hb⟩ := exists_simpleClass_eval k r
  have he : wordElement simpleWeyl a = wordElement simpleWeyl b := by
    apply Subtype.ext
    change wordProd simpleWeyl a = wordProd simpleWeyl b
    rw [← quotientToWeyl_eval k a, ← quotientToWeyl_eval k b, ha, hb]
    exact h
  exact ha.symm.trans ((simpleClass_eval_eq k a b he).trans hb)

def quotientWeylEquiv : TorusQuotient k ≃* datum.weylGroup :=
  MulEquiv.ofBijective (quotientToWeyl k)
    ⟨quotientToWeyl_injective k, quotientToWeyl_surjective k⟩

theorem quotientWeylEquiv_apply (q : TorusQuotient k) :
    quotientWeylEquiv k q = quotientToWeyl k q := rfl

theorem quotientWeylEquiv_simple (i : Fin 8) :
    quotientWeylEquiv k (simpleClass k i) = simpleWeyl i :=
  quotientToWeyl_simple k i

end Feit.TypeA4PairTorusWeylEquivalenceR25
