import Feit.TypeAOldTorusLatticeParametrizationR9

/-! An exact reformulation of membership in the existing old rational
series using native lattice parameters. The original dual parameter,
chosen torus, published U, toral columns and character inner product remain
unchanged. This introduces no new series or product source domain. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOldLatticeSeriesR9
open ClassicalBlockRationalDLInterfaceR7 TypeADiagonalLatticesR8
open TypeAOldTorusLatticePointsR9 TypeAOldPrimalTorusHomR9
open ClassicalToralDualityEvaluationInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool)
variable (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (hk : 0<k)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (hq : Nat.card F=p^k)
  (U : PublishedSource F L p psi) (hEval : ToralDualityEvaluationInput F L p psi U)
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k D.graph

include hEval in
theorem mem_series_iff (s : rationalDual F L D lower)
    (chi : Irr (rationalGroup F L D lower)) :
    chi∈series p psi U D lower s ↔
      ∃ (T : TorusPair F L D lower) (x : Character (Fin D.n)),
        (pointHom F L D lower T p k hk psi hq
          (Multiplicative.ofAdd (QuotientAddGroup.mk'
            (TypeADiagonalPeriodR8.characterEnd (Fin D.n) T.permutation q-1).range x))).val=s ∧
        characterInnerProduct
          (fun g=>(U.toralColumn D lower T (complexCharacter F L D lower T p psi x) g:ℂ))
          (fun g=>chi g)≠0 := by
  constructor
  · rintro ⟨T,hs,hinner⟩
    obtain ⟨x,hx,hchar,hcolumn⟩ := TypeAOldTorusLatticeParametrizationR9.exists_same_parameter
      F L D lower T p k hk psi hq U hEval ⟨s,hs⟩
    refine ⟨T,x,congrArg Subtype.val hx,?_⟩
    rw [←hcolumn]
    exact hinner
  · rintro ⟨T,x,hpoint,hinner⟩
    let t := pointHom F L D lower T p k hk psi hq
      (Multiplicative.ofAdd (QuotientAddGroup.mk'
        (TypeADiagonalPeriodR8.characterEnd (Fin D.n) T.permutation q-1).range x))
    have hs : s∈dualTorusPoints F L D lower T := by
      rw [←hpoint]
      exact t.property
    refine ⟨T,hs,?_⟩
    have he : (⟨s,hs⟩ : dualTorusPoints F L D lower T)=t := Subtype.ext hpoint.symm
    rw [he]
    change characterInnerProduct
      (fun g=>(U.toralColumn D lower T
        (U.dualCharacter D lower T (pointHom F L D lower T p k hk psi hq
          (Multiplicative.ofAdd (QuotientAddGroup.mk'
            (TypeADiagonalPeriodR8.characterEnd (Fin D.n) T.permutation q-1).range x)))) g:ℂ))
      (fun g=>chi g)≠0
    rw [TypeAOldTorusLatticeCharacterR9.dualCharacter_eq F L D lower T p k hk psi hq U hEval]
    exact hinner

end Feit.TypeAOldLatticeSeriesR9
