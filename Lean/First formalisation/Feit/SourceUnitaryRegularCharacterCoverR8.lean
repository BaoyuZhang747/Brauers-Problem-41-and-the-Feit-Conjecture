import Feit.SourceUnitaryRegularWordCoverR8
import Feit.RegularExtensionCharacterStabilizersR8
import Feit.RegularSemilinearCoverR8
import Feit.SourceUnitaryRationalSupplementR7

/-! The SAME-h/e unitary source lower regular subgroup gives the literal
finite semilinear A0=N*B0 cover, retaining the entire scalar subgroup. -/
noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryRegularCharacterCoverR8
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

open SourceUnitaryRegularWordCoverR8

def A (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (chi : Irr (standardSU F K hquad n)) (a t : StandardUnitaryRegularExtensionR8.Extension F K hquad n p) :=
  StandardUnitaryRegularExtensionR8.stabilizer F K hquad n p chi ⊓ A0 F K hquad n p a t

def B (chi : Irr (standardSU F K hquad n)) (a t : StandardUnitaryRegularExtensionR8.Extension F K hquad n p) :=
  StandardUnitaryRegularExtensionR8.stabilizer F K hquad n p chi ⊓ B0 F L d n lam hn hLang K hquad e w p a t

theorem exists_B_factor (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)
    (chi : Irr (standardSU F K hquad n)) (a t : StandardUnitaryRegularExtensionR8.Extension F K hquad n p)
    (x : A F K hquad n p chi a t) :
    ∃s : standardSU F K hquad n,∃b : B F L d n lam hn hLang K hquad e w p chi a t,
      x.val=StandardUnitaryRegularExtensionR8.special F K hquad n p s*b.val := by
  obtain ⟨s,b,hb⟩ := SourceUnitaryRegularWordCoverR8.cover F L d n lam hn hLang K hquad e w p hw a t ⟨x.val,x.property.2⟩
  have hchi := x.property.1
  change Irr.automorphism (StandardUnitaryRegularExtensionR8.action F K hquad n p x.val) chi=chi at hchi
  rw [hb,RegularCharacterSeriesSupplementR7.product_character
    (standardSU F K hquad n) (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)
    (StandardUnitaryRegularExtensionR8.special F K hquad n p) (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p)
    (StandardUnitaryRegularExtensionR8.action F K hquad n p) (StandardUnitaryRegularExtensionR8.special_conjugation F K hquad n p)] at hchi
  exact ⟨s,⟨b.val,hchi,b.property⟩,hb⟩

theorem A_eq_special_sup_B (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)
    (chi : Irr (standardSU F K hquad n)) (a t : StandardUnitaryRegularExtensionR8.Extension F K hquad n p) :
    A F K hquad n p chi a t=(StandardUnitaryRegularExtensionR8.special F K hquad n p).range⊔B F L d n lam hn hLang K hquad e w p chi a t := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s,b,hb⟩ := exists_B_factor F L d n lam hn hLang K hquad e w p hw chi a t ⟨x,hx⟩
    change x=StandardUnitaryRegularExtensionR8.special F K hquad n p s*b.val at hb
    rw [hb]
    exact ((StandardUnitaryRegularExtensionR8.special F K hquad n p).range⊔B F L d n lam hn hLang K hquad e w p chi a t).mul_mem
      (Subgroup.mem_sup_left ⟨s,rfl⟩) (Subgroup.mem_sup_right b.property)
  · apply sup_le
    · rintro x ⟨s,rfl⟩
      refine ⟨?_,?_⟩
      · exact RegularCharacterSeriesSupplementR7.inner_character
          (standardSU F K hquad n) (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)
          (StandardUnitaryRegularExtensionR8.special F K hquad n p) (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p)
          (StandardUnitaryRegularExtensionR8.action F K hquad n p) (StandardUnitaryRegularExtensionR8.special_conjugation F K hquad n p) s chi
      · exact Subgroup.mem_sup_left ⟨_,rfl⟩
    · intro x hx
      refine ⟨hx.1,?_⟩
      exact (sup_le (le_trans (Subgroup.map_le_range _ _) le_sup_left) le_sup_right) hx.2

end Feit.SourceUnitaryRegularCharacterCoverR8
