import Feit.TypeAOldTorusLatticePointsR9
import Feit.TypeALatticePointExhaustionR9
import Feit.TypeAOldTorusChartExhaustionR9

/-! The SAME native lattice cokernel parametrizes every point of the old
chosen dual torus. Coordinate existence and fixedness are derived from the
actual torus membership; no arbitrary stable-torus recognition is asserted. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOldTorusLatticeExhaustionR9
open ClassicalBlockRationalDLInterfaceR7 TypeADiagonalLatticesR8
open TypeADiagonalTorusRepresentationR8 TypeALatticeProjectivePointsR8
open TypeAOldTorusChartsR9 TypeAOldTorusLatticePointsR9
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)
variable (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (hk : 0<k)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (hq : Nat.card F=p^k)

theorem pointHom_surjective : Function.Surjective (pointHom F L D lower T p k hk psi hq) := by
  intro s
  obtain ⟨t,hc,ht⟩ := TypeAOldTorusChartExhaustionR9.exists_coordinates F L D lower T s
  have hn : torusWord (Fin D.n) T.permutation p k D.graph L (baseIndex F L D) t=t := by
    rw [TypeALatticeProjectiveFixedR8.torusWord_eq_action]
    change TypeAProjectiveDiagonalEmbeddingR8.quotientAction (Fin D.n) L T.permutation.symm
      (ScalarLabelOptionalFieldR7.unitAction L D.graph
        (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L)) t=t at ht
    rw [frobenius_eq F L p k hq] at ht
    exact ht
  obtain ⟨x,hx⟩ := TypeALatticePointExhaustionR9.torusPoint_exhaustive
    (Fin D.n) T.permutation p k hk D.graph L psi (baseIndex F L D) t hn
  refine ⟨Multiplicative.ofAdd x,Subtype.ext (Subtype.ext ?_)⟩
  rw [pointHom_value]
  change chart F L D lower T
    (torusPoint (Fin D.n) T.permutation p k hk D.graph L psi (baseIndex F L D) x)=s.val.val
  rw [hx]
  exact hc

def pointEquiv : Multiplicative (TypeAOldTorusLatticePointsR9.Cokernel F L D lower T p k) ≃*
    dualTorusPoints F L D lower T :=
  MulEquiv.ofBijective (pointHom F L D lower T p k hk psi hq)
    ⟨pointHom_injective F L D lower T p k hk psi hq,
      pointHom_surjective F L D lower T p k hk psi hq⟩

theorem exists_integral_parameter (s : dualTorusPoints F L D lower T) :
    ∃x : Character (Fin D.n),pointHom F L D lower T p k hk psi hq
      (Multiplicative.ofAdd (QuotientAddGroup.mk'
        (TypeADiagonalPeriodR8.characterEnd (Fin D.n) T.permutation
          (SignedPrimeTorusDenominatorR8.signedPrimePower p k D.graph)-1).range x))=s := by
  obtain ⟨c,hc⟩ := pointHom_surjective F L D lower T p k hk psi hq s
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective
    (TypeADiagonalPeriodR8.characterEnd (Fin D.n) T.permutation
      (SignedPrimeTorusDenominatorR8.signedPrimePower p k D.graph)-1).range c.toAdd
  refine ⟨x,?_⟩
  rw [hx]
  exact hc

end Feit.TypeAOldTorusLatticeExhaustionR9
