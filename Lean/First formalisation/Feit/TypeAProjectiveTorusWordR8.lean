import Feit.TypeAProjectiveDiagonalEmbeddingR8
import Feit.SignedPrimeTorusDenominatorR8

/-! The signed prime-power word on actual diagonal PGL points.  Replacing
e by e.symm gives the literal tuple i ↦ t(e i)^q, matching the opposite
cocharacter-lattice pullback.  Only geometric-point Frobenius is inverted;
no inverse scheme morphism or toral completeness claim is made. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProjectiveTorusWordR8
open TypeADiagonalTorusRepresentationR8 TypeAProjectiveDiagonalEmbeddingR8
variable (L : Type*) [Field L] [IsAlgClosed L]
variable (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (b : Bool)

theorem unitAction_power (u : Lˣ) :
    ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) u=
      u^(SignedPrimeTorusDenominatorR8.signedPrimePower p k b) := by
  have hf : ScalarLabelFieldCentralizerR6.unitAction L (iterateFrobeniusEquiv L p k) u=
      u^(p^k) := by
    apply Units.ext
    rfl
  cases b
  · simpa only [ScalarLabelOptionalFieldR7.unitAction,
      SignedPrimeTorusDenominatorR8.signedPrimePower, Bool.false_eq_true,
      if_false, ←Nat.cast_pow, zpow_natCast] using hf
  · change (ScalarLabelFieldCentralizerR6.unitAction L (iterateFrobeniusEquiv L p k) u)⁻¹=_
    rw [hf]
    simp only [SignedPrimeTorusDenominatorR8.signedPrimePower, if_true,
      zpow_neg, ←Nat.cast_pow, zpow_natCast]

variable (I : Type*) [Fintype I] [DecidableEq I]

theorem quotientAction_power (e : Equiv.Perm I) (t : I→Lˣ) :
    quotientAction I L e.symm
      (ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k))
        (QuotientGroup.mk' (commonScalar I Lˣ).range t)=
      QuotientGroup.mk' (commonScalar I Lˣ).range
        (fun i=>t (e i)^(SignedPrimeTorusDenominatorR8.signedPrimePower p k b)) := by
  rw [quotientAction_mk]
  congr 1
  funext i
  exact unitAction_power L p k b (t (e i))

theorem action_diagonal_power (e : Equiv.Perm I) (t : I→Lˣ) :
    ProjectiveMatrixFrobeniusR7.action I L e.symm b (iterateFrobeniusEquiv L p k)
      (Matrix.ProjGenLinGroup.mk (ProjectiveDiagonalCentralizerR6.diagonalUnit L I t))=
      Matrix.ProjGenLinGroup.mk (ProjectiveDiagonalCentralizerR6.diagonalUnit L I
        (fun i=>t (e i)^(SignedPrimeTorusDenominatorR8.signedPrimePower p k b))) := by
  change ProjectiveMatrixFrobeniusR7.action I L e.symm b (iterateFrobeniusEquiv L p k)
    (embedding I L (QuotientGroup.mk' (commonScalar I Lˣ).range t))=_
  rw [action_embedding,quotientAction_power,embedding_mk]

end Feit.TypeAProjectiveTorusWordR8
