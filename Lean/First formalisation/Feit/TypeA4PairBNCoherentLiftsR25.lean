import Feit.TypeA4PairBNCoxeterCoordinatesR25
import Feit.InvolutionParabolicDiamondR18

/-! Reduced words give coherent representatives in the SAME constructed BN
normalizer. Only the actual matrix braid relations are used in the target;
the simple representatives are not asserted to square to one. The longest
representative agrees with the original quarter-turn square up to a derived
left torus factor. Root-family identification remains separate. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairBNCoherentLiftsR25
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairActualWeylR21 TypeA4PairSimpleRootGeometryR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairSignedWeylActionR21
open TypeA4PairAdjacentWeylBraidR22 TypeA4PairOrthogonalWeylCommutationR22
open TypeA4PairQuarterTurnUnitR21 TypeA4PairQuarterTurnReflectionWordR20
open TypeA4PairQuarterTurnTorusInversionR22 TypeA4PairTorusWeylSubgroupR23
open TypeA4PairTorusWeylQuotientR23 TypeA4PairTorusWeylSurjectionR23
open TypeA4PairTorusWeylEquivalenceR25 TypeA4PairWeylMinimumLengthR23
open TypeA4PairWeylReducedSublistR23 TypeA4PairWeylPairLongestR25
open TypeA4PairRationalRootBaseR21 TypeA4PairBNQuotientR25
open TypeA4PairBNCoxeterCoordinatesR25 InvolutionWordLengthR17
open InvolutionReducedWordsR17 ReducedWordEvaluationR17

attribute [local instance] rootFintype matrixTorus_normal_in_matrixN

variable (k : Type*) [CommRing k] [Nontrivial k]

theorem simpleRepresentative_commute (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) :
    simpleRepresentative k i * simpleRepresentative k j =
      simpleRepresentative k j * simpleRepresentative k i := by
  apply Subtype.ext
  apply Subtype.ext
  exact simpleUnit_commute k i j hc

theorem simpleRepresentative_braid (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    simpleRepresentative k i * simpleRepresentative k j * simpleRepresentative k i =
      simpleRepresentative k j * simpleRepresentative k i * simpleRepresentative k j := by
  apply Subtype.ext
  apply Subtype.ext
  exact simpleUnit_braid k i j hc

theorem simpleRepresentative_alternating (i j : Fin 8) (hij : i ≠ j) :
    eval (simpleRepresentative k) (CoxeterSystem.alternatingWord i j (pairLength i j)) =
      eval (simpleRepresentative k) (CoxeterSystem.alternatingWord j i (pairLength i j)) := by
  rcases simple_pairing_cases i j hij with hc | hc
  · simpa [pairLength, hij, hc, eval, CoxeterSystem.alternatingWord] using
      simpleRepresentative_commute k i j hc
  · have hc0 : pairingHom (basisRoot i).val (basisRoot j).val ≠ 0 := by omega
    simpa [pairLength, hij, hc0, eval, CoxeterSystem.alternatingWord, mul_assoc] using
      (simpleRepresentative_braid k i j hc).symm

theorem simpleRepresentative_diamond :
    BraidPrefixDiamond simpleWeyl simple_square (simpleRepresentative k) :=
  InvolutionParabolicDiamondR18.braidPrefixDiamond simpleWeyl simple_square
    (simpleRepresentative k) exists_reduced_sublist pairLength pair_two_descents
    (simpleRepresentative_alternating k)

theorem simpleRepresentative_eval_eq (a b : List (Fin 8))
    (ha : IsReduced simpleWeyl simple_square a)
    (hb : IsReduced simpleWeyl simple_square b)
    (he : wordElement simpleWeyl a = wordElement simpleWeyl b) :
    eval (simpleRepresentative k) a = eval (simpleRepresentative k) b :=
  ReducedWordEvaluationR17.eval_eq_of_reduced simpleWeyl simple_square
    (simpleRepresentative k) (simpleRepresentative_diamond k) a b ha hb he

def sourceElement (q : (subgroups k).W) : generated simpleWeyl :=
  TypeA4PairWeylCoxeterSystemR25.generatedWeylEquiv.symm (integralWeylEquiv k q)

theorem sourceElement_val (q : (subgroups k).W) :
    (sourceElement k q).val = integralWeylEquiv k q :=
  TypeA4PairWeylCoxeterSystemR25.generatedWeylEquiv.apply_symm_apply _

def chosenWord (q : (subgroups k).W) : List (Fin 8) :=
  Classical.choose (exists_reduced simpleWeyl simple_square (sourceElement k q))

theorem chosenWord_value (q : (subgroups k).W) :
    wordElement simpleWeyl (chosenWord k q) = sourceElement k q :=
  (Classical.choose_spec (exists_reduced simpleWeyl simple_square (sourceElement k q))).1

theorem chosenWord_reduced (q : (subgroups k).W) :
    IsReduced simpleWeyl simple_square (chosenWord k q) := by
  change length simpleWeyl simple_square (wordElement simpleWeyl (chosenWord k q)) = _
  rw [chosenWord_value]
  exact (Classical.choose_spec
    (exists_reduced simpleWeyl simple_square (sourceElement k q))).2.symm

def lift (q : (subgroups k).W) : (subgroups k).N :=
  eval (simpleRepresentative k) (chosenWord k q)

theorem integral_quotient_eval (a : List (Fin 8)) :
    integralWeylEquiv k
      (QuotientGroup.mk' ((subgroups k).B.subgroupOf (subgroups k).N)
        (eval (simpleRepresentative k) a)) = (wordElement simpleWeyl a).val := by
  induction a with
  | nil => exact map_one (integralWeylEquiv k)
  | cons i a ih =>
    rw [eval_cons, map_mul]
    change integralWeylEquiv k (simpleQuotient k i *
      QuotientGroup.mk' ((subgroups k).B.subgroupOf (subgroups k).N)
        (eval (simpleRepresentative k) a)) =
      simpleWeyl i * (wordElement simpleWeyl a).val
    rw [map_mul, integralWeylEquiv_simple, ih]

theorem lift_quotient (q : (subgroups k).W) :
    QuotientGroup.mk' ((subgroups k).B.subgroupOf (subgroups k).N) (lift k q) = q := by
  apply (integralWeylEquiv k).injective
  rw [lift, integral_quotient_eval, chosenWord_value, sourceElement_val]

theorem support_word_source (a : List base.support) :
    wordElement simpleWeyl (a.map supportEquiv.symm) =
      sourceElement k ((coxeterSystem k).wordProd a) := by
  apply Subtype.ext
  exact ((TypeA4PairWeylLongestR25.system_wordProd (a.map supportEquiv.symm)).symm.trans
    (wordProd_integral k a).symm).trans (sourceElement_val k _).symm

theorem support_word_reduced (a : List base.support)
    (ha : (coxeterSystem k).IsReduced a) :
    IsReduced simpleWeyl simple_square (a.map supportEquiv.symm) := by
  change length simpleWeyl simple_square
    (wordElement simpleWeyl (a.map supportEquiv.symm)) = _
  calc
    _ = TypeA4PairWeylCoxeterSystemR25.coxeterSystem.length
        (wordElement simpleWeyl (a.map supportEquiv.symm)).val :=
      (TypeA4PairWeylLongestR25.system_length_generated _).symm
    _ = TypeA4PairWeylCoxeterSystemR25.coxeterSystem.length
        (integralWeylEquiv k ((coxeterSystem k).wordProd a)) :=
      congrArg TypeA4PairWeylCoxeterSystemR25.coxeterSystem.length
        ((TypeA4PairWeylLongestR25.system_wordProd _).symm.trans
          (wordProd_integral k a).symm)
    _ = (coxeterSystem k).length ((coxeterSystem k).wordProd a) := (length_eq k _).symm
    _ = a.length := ha.eq
    _ = (a.map supportEquiv.symm).length := (List.length_map ..).symm

theorem lift_reduced (a : List base.support) (ha : (coxeterSystem k).IsReduced a) :
    lift k ((coxeterSystem k).wordProd a) =
      (a.map (fun i => simpleRepresentative k (supportEquiv.symm i))).prod := by
  have he := (chosenWord_value k ((coxeterSystem k).wordProd a)).trans
    (support_word_source k a).symm
  have h := simpleRepresentative_eval_eq k _ _ (chosenWord_reduced k _)
    (support_word_reduced k a ha) he
  simpa only [lift, eval, List.map_map, Function.comp_def] using h

theorem lift_one : lift k 1 = 1 := by
  have h : (coxeterSystem k).IsReduced [] := by
    change (coxeterSystem k).length ((coxeterSystem k).wordProd []) = 0
    rw [CoxeterSystem.wordProd_nil, CoxeterSystem.length_one]
  simpa only [CoxeterSystem.wordProd_nil, List.map_nil, List.prod_nil] using
    lift_reduced k [] h

theorem lift_simple (i : base.support) :
    lift k ((coxeterSystem k).simple i) = simpleRepresentative k (supportEquiv.symm i) := by
  have h : (coxeterSystem k).IsReduced [i] := by
    change (coxeterSystem k).length ((coxeterSystem k).wordProd [i]) = 1
    rw [CoxeterSystem.wordProd_singleton, CoxeterSystem.length_simple]
  simpa only [CoxeterSystem.wordProd_singleton, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] using lift_reduced k [i] h

theorem lift_simple_val (i : base.support) :
    (lift k ((coxeterSystem k).simple i)).val.val =
      simpleUnit k (supportEquiv.symm i) := by
  rw [lift_simple, simpleRepresentative_val]

theorem coherent_lifts (a : List base.support) (ha : (coxeterSystem k).IsReduced a) :
    lift k ((coxeterSystem k).wordProd a) =
      (a.map (fun i => lift k ((coxeterSystem k).simple i))).prod := by
  simp_rw [lift_simple]
  exact lift_reduced k a ha

def quarterSquareRepresentative : (subgroups k).N :=
  (normalizerEquiv k).symm
    ⟨quarterTurnUnit k ^ 2, (matrixN k).pow_mem (quarterTurnUnit_mem_matrixN k) 2⟩

theorem quarterSquareRepresentative_val :
    (quarterSquareRepresentative k).val.val = quarterTurnUnit k ^ 2 := rfl

theorem quarterSquare_quotient :
    QuotientGroup.mk' ((subgroups k).B.subgroupOf (subgroups k).N)
      (quarterSquareRepresentative k) = longest k := by
  let π : matrixN k →* TorusQuotient k :=
    QuotientGroup.mk' ((matrixTorus k).subgroupOf (matrixN k))
  let n : matrixN k := ⟨quarterTurnUnit k, quarterTurnUnit_mem_matrixN k⟩
  have hn : normalizerEquiv k (quarterSquareRepresentative k) = n ^ 2 :=
    (normalizerEquiv k).apply_symm_apply _
  have hq : quotientEquiv k
      (QuotientGroup.mk' ((subgroups k).B.subgroupOf (subgroups k).N)
        (quarterSquareRepresentative k)) = π (n ^ 2) :=
    (quotientEquiv_mk k _).trans (congrArg π hn)
  have hw : quotientToWeyl k (π n) = quarterTurnWeyl :=
    quotientToWeyl_word k TypeA4QuarterTurnWordCertificateR20.reflectionWord
  have hp : quotientToWeyl k (π (n ^ 2)) = quarterTurnWeyl ^ 2 := by
    rw [map_pow, map_pow, hw]
  apply (integralWeylEquiv k).injective
  exact ((congrArg (quotientToWeyl k) hq).trans hp).trans (longest_integral k).symm

theorem longest_torus_factor :
    ∃ t ∈ matrixTorus k,
      (lift k (longest k)).val.val = t * quarterTurnUnit k ^ 2 := by
  let L := lift k (longest k)
  let Q := quarterSquareRepresentative k
  have hq : QuotientGroup.mk' ((subgroups k).B.subgroupOf (subgroups k).N) L =
      QuotientGroup.mk' ((subgroups k).B.subgroupOf (subgroups k).N) Q :=
    (lift_quotient k (longest k)).trans (quarterSquare_quotient k).symm
  have ht : L / Q ∈ (subgroups k).B.subgroupOf (subgroups k).N :=
    QuotientGroup.eq_iff_div_mem.mp hq
  change L / Q ∈ (borel k).subgroupOf (normalizer k) at ht
  rw [denominator_eq_comap] at ht
  change (L / Q).val.val ∈ matrixTorus k at ht
  refine ⟨(L / Q).val.val, ht, ?_⟩
  exact (congrArg (fun x : (subgroups k).N => x.val.val) (div_mul_cancel L Q)).symm

end Feit.TypeA4PairBNCoherentLiftsR25
