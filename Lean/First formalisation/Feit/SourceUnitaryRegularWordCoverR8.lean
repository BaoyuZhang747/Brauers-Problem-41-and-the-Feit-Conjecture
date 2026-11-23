import Feit.StandardUnitaryRegularExtensionR8
import Feit.RegularSemilinearCoverR8
import Feit.SourceUnitaryRationalSupplementR7

/-! The SAME-h/e unitary source lower regular subgroup gives the literal
finite semilinear A0=N*B0 cover, retaining the entire scalar subgroup. -/
noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryRegularWordCoverR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryRationalSubgroupR6 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (w : Index L (inverseFrobenius F L) d n lam→ℤ)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def A0 (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (a t : StandardUnitaryRegularExtensionR8.Extension F K hquad n p) :=
  RegularSemilinearCoverR8.upper (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (Subgroup.closure {a,t})

def B0 (a t : StandardUnitaryRegularExtensionR8.Extension F K hquad n p) :=
  RegularSemilinearCoverR8.lower (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (rationalL F L d n lam hn hLang K hquad e w) (Subgroup.closure {a,t})

theorem cover (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)
    (a t : StandardUnitaryRegularExtensionR8.Extension F K hquad n p) (x : A0 F K hquad n p a t) :
    ∃s : standardSU F K hquad n,∃b : B0 F L d n lam hn hLang K hquad e w p a t,
      x.val=StandardUnitaryRegularExtensionR8.special F K hquad n p s*b.val :=
  RegularSemilinearCoverR8.exists_special_lower (toGU F K hquad n)
    (RegularGroupConjugationR7.Unitary.action F K hquad n) (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (StandardUnitaryRegularActionR8.specialAction F K hquad n p)
    (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)
    (RegularGroupConjugationR7.Unitary.action_square F K hquad n) (StandardUnitaryRegularActionR8.square F K hquad n p)
    (rationalL F L d n lam hn hLang K hquad e w) (Subgroup.closure {a,t})
    (SourceUnitaryRationalSupplementR7.exists_special_factor F L d n lam hn hLang K hquad e w hw) x

theorem scalars_le_B0 (a t : StandardUnitaryRegularExtensionR8.Extension F K hquad n p) :
    StandardUnitaryRegularExtensionR8.scalars F K hquad n p≤B0 F L d n lam hn hLang K hquad e w p a t := by
  rintro x ⟨c,rfl⟩
  exact Subgroup.mem_sup_left ⟨RegularScalarKernelR8.Unitary.scalar F K hquad n c,
    SourceUnitaryRationalSupplementR7.scalar_mem F L d n lam hn hLang K hquad e w c.val _ rfl,rfl⟩

end Feit.SourceUnitaryRegularWordCoverR8
