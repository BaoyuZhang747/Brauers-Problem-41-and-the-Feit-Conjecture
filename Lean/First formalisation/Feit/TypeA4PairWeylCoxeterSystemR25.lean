import Feit.TypeA4PairWeylPairLongestR25
import Feit.TypeA4PairTorusWeylSurjectionR23
import Feit.InvolutionParabolicDiamondR18
import Feit.InvolutionWordEvaluationR17
import Mathlib.GroupTheory.Coxeter.Basic

/-! The actual simple system presents the original integral Weyl group.
The canonical Coxeter group is compared by forward word products, using the
proved pair-longest theorem. No presentation or Coxeter hypothesis is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWeylCoxeterSystemR25
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20
open TypeA4PairRootDatumR21 TypeA4PairActualWeylR21
open TypeA4PairWeylPermutationGenerationR23 TypeA4PairTorusWeylSurjectionR23
open TypeA4PairWeylMinimumLengthR23 TypeA4PairWeylReducedSublistR23
open TypeA4PairWeylPairLongestR25 InvolutionWordLengthR17 ReducedWordEvaluationR17

local notation "H" => generated simpleWeyl
local notation "si" => wordElement simpleWeyl

def coxeterMatrix : CoxeterMatrix (Fin 8) where
  M := pairLength
  isSymm := Matrix.IsSymm.ext fun i j => pairLength_symm i j
  diagonal i := by simp [pairLength]
  off_diagonal i j hij := by
    simp only [pairLength, if_neg hij]
    split_ifs <;> omega

theorem coxeterMatrix_apply (i j : Fin 8) : coxeterMatrix i j = pairLength i j := rfl

private theorem involution_braid_cube {W : Type*} [Group W] (a b : W)
    (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b * a = b * a * b) : (a * b) ^ 3 = 1 := by
  have hia : a⁻¹ = a := (eq_inv_of_mul_eq_one_left ha).symm
  have hib : b⁻¹ = b := (eq_inv_of_mul_eq_one_left hb).symm
  have hinv : (b * a * b)⁻¹ = b * a * b := by
    simp only [mul_inv_rev, hia, hib, mul_assoc]
  calc
    (a * b) ^ 3 = (a * b * a) * (b * a * b) := by
      simp only [pow_three', mul_assoc]
    _ = (b * a * b) * (b * a * b) := by rw [hab]
    _ = 1 := by simpa only [hinv] using mul_inv_cancel (b * a * b)

theorem simple_pair_pow (i j : Fin 8) :
    (simpleWeyl i * simpleWeyl j) ^ pairLength i j = 1 := by
  by_cases hij : i = j
  · subst j
    simp only [simple_square, one_pow]
  · rcases TypeA4PairSimpleRootGeometryR22.simple_pairing_cases i j hij with hc | hc
    · have hcomm : Commute (simpleWeyl i) (simpleWeyl j) := simpleWeyl_commute i j hc
      rw [pairLength, if_neg hij, if_pos hc, hcomm.mul_pow]
      simp only [pow_two, simple_square, one_mul]
    · have hc0 : pairingHom (basisRoot i).val (basisRoot j).val ≠ 0 := by omega
      rw [pairLength, if_neg hij, if_neg hc0]
      exact involution_braid_cube _ _ (simple_square i) (simple_square j)
        (simpleWeyl_braid i j hc)

def generator (i : Fin 8) : H := si [i]

theorem liftable : coxeterMatrix.IsLiftable generator := by
  intro i j
  apply Subtype.ext
  change ((si [i]).val * (si [j]).val) ^ pairLength i j = 1
  rw [simpleElement_val, simpleElement_val]
  exact simple_pair_pow i j

def presentationMap : coxeterMatrix.Group →* H :=
  coxeterMatrix.toCoxeterSystem.lift ⟨generator, liftable⟩

theorem presentationMap_simple (i : Fin 8) :
    presentationMap (coxeterMatrix.simple i) = si [i] :=
  CoxeterSystem.lift_apply_simple _ _ i

theorem presentationMap_word (a : List (Fin 8)) :
    presentationMap (coxeterMatrix.toCoxeterSystem.wordProd a) = si a := by
  induction a with
  | nil => exact map_one presentationMap
  | cons i a ih =>
    have hm : presentationMap (coxeterMatrix.simple i *
        coxeterMatrix.toCoxeterSystem.wordProd a) =
        presentationMap (coxeterMatrix.simple i) *
          presentationMap (coxeterMatrix.toCoxeterSystem.wordProd a) :=
      map_mul presentationMap _ _
    exact hm.trans ((congrArg₂ (fun x y : H => x * y)
      (presentationMap_simple i) ih).trans (wordElement_append simpleWeyl [i] a).symm)

theorem presentationMap_surjective : Function.Surjective presentationMap := by
  intro w
  obtain ⟨a, ha⟩ := exists_word simpleWeyl simple_square w
  exact ⟨coxeterMatrix.toCoxeterSystem.wordProd a, (presentationMap_word a).trans ha⟩

theorem canonical_alternating (i j : Fin 8) (hij : i ≠ j) :
    eval coxeterMatrix.simple (CoxeterSystem.alternatingWord i j (pairLength i j)) =
      eval coxeterMatrix.simple (CoxeterSystem.alternatingWord j i (pairLength i j)) := by
  change coxeterMatrix.toCoxeterSystem.wordProd
      (CoxeterSystem.alternatingWord i j (pairLength i j)) =
    coxeterMatrix.toCoxeterSystem.wordProd
      (CoxeterSystem.alternatingWord j i (pairLength i j))
  simpa only [CoxeterSystem.braidWord, coxeterMatrix_apply, pairLength_symm i j] using
    coxeterMatrix.toCoxeterSystem.wordProd_braidWord_eq i j

theorem canonical_diamond :
    BraidPrefixDiamond simpleWeyl simple_square coxeterMatrix.simple :=
  InvolutionParabolicDiamondR18.braidPrefixDiamond simpleWeyl simple_square
    coxeterMatrix.simple exists_reduced_sublist pairLength pair_two_descents
    canonical_alternating

theorem presentationMap_injective : Function.Injective presentationMap := by
  intro x y hxy
  obtain ⟨a, ha⟩ := coxeterMatrix.toCoxeterSystem.wordProd_surjective x
  obtain ⟨b, hb⟩ := coxeterMatrix.toCoxeterSystem.wordProd_surjective y
  have hprod : si a = si b :=
    (presentationMap_word a).symm.trans
      ((congrArg presentationMap ha).trans (hxy.trans
        ((congrArg presentationMap hb).symm.trans (presentationMap_word b))))
  have hev : eval coxeterMatrix.simple a = eval coxeterMatrix.simple b :=
    InvolutionWordEvaluationR17.eval_eq_of_wordElement_eq
      simpleWeyl simple_square coxeterMatrix.simple
      (fun i => coxeterMatrix.toCoxeterSystem.simple_mul_simple_self i)
      canonical_diamond length_simple_mul_dichotomy a b hprod
  have ha' : eval coxeterMatrix.simple a = x := ha
  have hb' : eval coxeterMatrix.simple b = y := hb
  exact ha'.symm.trans (hev.trans hb')

def generatedSystem : CoxeterSystem coxeterMatrix H :=
  ⟨(MulEquiv.ofBijective presentationMap
    ⟨presentationMap_injective, presentationMap_surjective⟩).symm⟩

theorem generatedSystem_simple (i : Fin 8) : generatedSystem.simple i = si [i] :=
  presentationMap_simple i

theorem generated_eq_top : generated simpleWeyl = ⊤ := by
  apply Subgroup.map_injective weylGroupToPerm_injective
  change (Subgroup.closure (Set.range simpleWeyl)).map datum.weylGroupToPerm =
    (⊤ : Subgroup datum.weylGroup).map datum.weylGroupToPerm
  rw [MonoidHom.map_closure, ← Set.range_comp', ← MonoidHom.range_eq_map,
    range_weylGroupToPerm_eq_simpleClosure]
  rfl

def generatedWeylEquiv : H ≃* datum.weylGroup :=
  (MulEquiv.subgroupCongr generated_eq_top).trans Subgroup.topEquiv

theorem generatedWeylEquiv_apply (w : H) : generatedWeylEquiv w = w.val := rfl

def coxeterSystem : CoxeterSystem coxeterMatrix datum.weylGroup :=
  generatedSystem.map generatedWeylEquiv

theorem coxeterSystem_simple (i : Fin 8) : coxeterSystem.simple i = simpleWeyl i := by
  change generatedWeylEquiv (generatedSystem.simple i) = simpleWeyl i
  rw [generatedSystem_simple, generatedWeylEquiv_apply, simpleElement_val]

end Feit.TypeA4PairWeylCoxeterSystemR25
