import Feit.TypeAOldTorusLatticePointsR9
import Feit.TypeALatticeNumeratorRelationR9
import Feit.TypeAOldPrimalTorusCoordinatesR9
import Feit.ClassicalToralDualityEvaluationInterfaceR7

/-! Evaluation of the fixed published dual character on the constructed
native lattice points. The only source input is the already registered
old toral-duality clause, at the SAME U, psi, T and original point.
The positive root order and one common constant are derived. -/
noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOldTorusLatticeEvaluationR9
open Matrix ClassicalBlockRationalDLInterfaceR7 TypeADiagonalLatticesR8
open TypeADiagonalFrobeniusR8 TypeALatticeNumeratorRelationR9
open TypeALatticeProjectiveRepresentativesR9 TypeAOldTorusLatticePointsR9
open TypeAOldTorusChartsR9 TypeAOldPrimalTorusCoordinatesR9
open ClassicalToralDualityEvaluationInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)
variable (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (hk : 0<k)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (hq : Nat.card F=p^k)
local notation "I" => Fin D.n
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k D.graph
local notation "d" => q^(orderOf T.permutation)-1
local notation "f" => TypeADiagonalPeriodR8.characterEnd I T.permutation q

theorem pointHom_representative (x : Character I) (a : I→ℤ)
    (ha : classOf I a=positiveNumerator I T.permutation p k D.graph x) :
    (pointHom F L D lower T p k hk psi hq
      (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x))).val.val=
      ProjGenLinGroup.mk (T.dualConjugator*
        ProjectiveDiagonalCentralizerR6.diagonalUnit L I
          (fun i=>positiveRoot I T.permutation p k hk D.graph L psi^a i)*T.dualConjugator⁻¹) := by
  rw [pointHom_value]
  change chart F L D lower T
    (TypeALatticeProjectivePointsR8.torusPoint I T.permutation p k hk D.graph L psi
      (baseIndex F L D) (QuotientAddGroup.mk' (f-1).range x))=_
  rw [torusPoint_positive_representative I T.permutation p k hk D.graph L psi
    (baseIndex F L D) x a ha,chart_mk]

variable (U : PublishedSource F L p psi)
  (hEval : ToralDualityEvaluationInput F L p psi U)

include hEval in
theorem dualCharacter_evaluation (x : Character I) (t : torusPoints F L D lower T) :
    U.dualCharacter D lower T
      (pointHom F L D lower T p k hk psi hq
        (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x))) t=
      (psi (Additive.toMul (evaluate I Lˣ (coordinates F L D lower T t) x))).val := by
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective (constant I).range
    (positiveNumerator I T.permutation p k D.graph x)
  obtain ⟨beta,hbeta⟩ := QuotientAddGroup.mk'_surjective (constant I).range x
  obtain ⟨c,hc⟩ := common_constant I T.permutation p k D.graph x a beta ha hbeta
  have hd : d≠0 := denominator_ne_zero I T.permutation p k hk D.graph
  have hpos : 0<(d).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd)
  have hrel : ∀i,signedCard F D.graph*a (T.permutation i)-a i=((d).natAbs:ℤ)*beta i+c := by
    rw [SignedPrimeTorusDenominatorR8.signedCard_eq F p k hq D.graph]
    exact hc
  have he := hEval D lower T (d).natAbs
    (positiveRoot I T.permutation p k hk D.graph L psi) a beta c
    (coordinates F L D lower T t).val
    (pointHom F L D lower T p k hk psi hq
      (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x))) t
    hpos (TypeARationalDiagonalR8.denominator_coprime I T.permutation p k hk D.graph)
    (positiveRoot_psi I T.permutation p k hk D.graph L psi) hrel
    (pointHom_representative F L D lower T p k hk psi hq x a ha)
    (coordinates_value F L D lower T t) (coordinates_product F L D lower T t)
  calc
    _ = (psi (∏i,(coordinates F L D lower T t).val i^beta i)).val := he
    _ = _ := by
      rw [←hbeta]
      change (psi (∏i,(coordinates F L D lower T t).val i^beta i)).val=
        (psi (Additive.toMul (evaluate I Lˣ (coordinates F L D lower T t)
          (classOf I beta)))).val
      rw [evaluate_class]

end Feit.TypeAOldTorusLatticeEvaluationR9
