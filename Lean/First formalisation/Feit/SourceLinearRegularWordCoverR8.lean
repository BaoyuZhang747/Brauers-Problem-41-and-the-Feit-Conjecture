import Feit.StandardLinearRegularExtensionR8
import Feit.RegularSemilinearCoverR8
import Feit.SourceLinearRationalSupplementR7

/-! SAME-source regular G and lower L in the genuine finite extension,
with two literal corrected generators. The source determinant supplement
proves A0=N*B0 without assuming a character-stabilizer decomposition. -/
noncomputable section
open scoped Classical
namespace Feit.SourceLinearRegularWordCoverR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearRationalWeightSubgroupR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam→ℤ)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def A0 (a t : StandardLinearRegularExtensionR8.Extension F n p) :=
  RegularSemilinearCoverR8.upper (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (Subgroup.closure {a,t})

def B0 (a t : StandardLinearRegularExtensionR8.Extension F n p) :=
  RegularSemilinearCoverR8.lower (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (rationalL F L d n lam hn hLang w) (Subgroup.closure {a,t})

theorem cover (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)
    (a t : StandardLinearRegularExtensionR8.Extension F n p) (x : A0 F n p a t) :
    ∃s : SpecialLinearGroup (Fin n) F,∃b : B0 F L d n lam hn hLang w p a t,
      x.val=StandardLinearRegularExtensionR8.special F n p s*b.val :=
  RegularSemilinearCoverR8.exists_special_lower SpecialLinearGroup.toGL
    (RegularGroupConjugationR7.Linear.action F n) (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p)
    (RegularGroupConjugationR7.Linear.inclusion_injective F n)
    (RegularGroupConjugationR7.Linear.action_square F n) (StandardLinearRegularActionR8.square F (Fin n) p)
    (rationalL F L d n lam hn hLang w) (Subgroup.closure {a,t})
    (SourceLinearRationalSupplementR7.exists_special_factor F L d n lam hn hLang w hw) x

theorem scalars_le_B0 (a t : StandardLinearRegularExtensionR8.Extension F n p) :
    StandardLinearRegularExtensionR8.scalars F n p≤B0 F L d n lam hn hLang w p a t := by
  rintro x ⟨c,rfl⟩
  exact Subgroup.mem_sup_left ⟨GeneralLinearGroup.scalar (Fin n) c,
    SourceLinearRationalSupplementR7.scalar_mem F L d n lam hn hLang w c,rfl⟩

end Feit.SourceLinearRegularWordCoverR8
