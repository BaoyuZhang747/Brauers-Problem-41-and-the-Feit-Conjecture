import Feit.TypeAOldTorusLatticeExhaustionR9
import Feit.TypeAOldTorusLatticeEvaluationR9

/-! Every point of the actual old dual torus has a representative at a
positive prime-to-p root selected by the SAME psi. The source character
map and its evaluation input are not used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOldTorusFractionDataR11
open Matrix ClassicalBlockRationalDLInterfaceR7 TypeADiagonalLatticesR8
open TypeALatticeProjectiveRepresentativesR9 TypeALatticeNumeratorRelationR9
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (hk : 0<k)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (hq : Nat.card F=p^k)

include hk hq in
theorem exists_representative (s : dualTorusPoints F L D lower T) :
    ∃ (h : ℕ) (xi : Lˣ) (a : Fin D.n→ℤ),
      0<h ∧ h.Coprime p ∧
      (psi xi).val=SignedComplexRootsR4.root (h:ℤ) ∧
      s.val.val=ProjGenLinGroup.mk (T.dualConjugator*
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n)
          (fun i=>xi^a i)*T.dualConjugator⁻¹) := by
  obtain ⟨x,hx⟩ := TypeAOldTorusLatticeExhaustionR9.exists_integral_parameter
    F L D lower T p k hk psi hq s
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective (constant (Fin D.n)).range
    (positiveNumerator (Fin D.n) T.permutation p k D.graph x)
  let d := (SignedPrimeTorusDenominatorR8.signedPrimePower p k D.graph)^orderOf T.permutation-1
  have hd : d≠0 := denominator_ne_zero (Fin D.n) T.permutation p k hk D.graph
  refine ⟨d.natAbs,positiveRoot (Fin D.n) T.permutation p k hk D.graph L psi,a,
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd),
    TypeARationalDiagonalR8.denominator_coprime (Fin D.n) T.permutation p k hk D.graph,
    positiveRoot_psi (Fin D.n) T.permutation p k hk D.graph L psi,?_⟩
  have he := TypeAOldTorusLatticeEvaluationR9.pointHom_representative
    F L D lower T p k hk psi hq x a ha
  rw [hx] at he
  exact he

end Feit.TypeAOldTorusFractionDataR11
