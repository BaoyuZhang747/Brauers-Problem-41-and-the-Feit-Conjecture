import Feit.SourceLinearRegularWordCoverR8
import Feit.RegularExtensionCharacterStabilizersR8
import Feit.RegularSemilinearCoverR8
import Feit.SourceLinearRationalSupplementR7

/-! SAME-source regular G and lower L in the genuine finite extension,
with two literal corrected generators. The source determinant supplement
proves A0=N*B0 without assuming a character-stabilizer decomposition. -/
noncomputable section
open scoped Classical
namespace Feit.SourceLinearRegularCharacterCoverR8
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

open SourceLinearRegularWordCoverR8

def A (chi : Irr (SpecialLinearGroup (Fin n) F)) (a t : StandardLinearRegularExtensionR8.Extension F n p) :=
  StandardLinearRegularExtensionR8.stabilizer F n p chi ⊓ A0 F n p a t

def B (chi : Irr (SpecialLinearGroup (Fin n) F)) (a t : StandardLinearRegularExtensionR8.Extension F n p) :=
  StandardLinearRegularExtensionR8.stabilizer F n p chi ⊓ B0 F L d n lam hn hLang w p a t

theorem exists_B_factor (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)
    (chi : Irr (SpecialLinearGroup (Fin n) F)) (a t : StandardLinearRegularExtensionR8.Extension F n p)
    (x : A F n p chi a t) :
    ∃s : SpecialLinearGroup (Fin n) F,∃b : B F L d n lam hn hLang w p chi a t,
      x.val=StandardLinearRegularExtensionR8.special F n p s*b.val := by
  obtain ⟨s,b,hb⟩ := SourceLinearRegularWordCoverR8.cover F L d n lam hn hLang w p hw a t ⟨x.val,x.property.2⟩
  have hchi := x.property.1
  change Irr.automorphism (StandardLinearRegularExtensionR8.action F n p x.val) chi=chi at hchi
  rw [hb,RegularCharacterSeriesSupplementR7.product_character
    (SpecialLinearGroup (Fin n) F) (StandardLinearRegularExtensionR8.Extension F n p)
    (StandardLinearRegularExtensionR8.special F n p) (StandardLinearRegularExtensionR8.special_injective F n p)
    (StandardLinearRegularExtensionR8.action F n p) (StandardLinearRegularExtensionR8.special_conjugation F n p)] at hchi
  exact ⟨s,⟨b.val,hchi,b.property⟩,hb⟩

theorem A_eq_special_sup_B (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)
    (chi : Irr (SpecialLinearGroup (Fin n) F)) (a t : StandardLinearRegularExtensionR8.Extension F n p) :
    A F n p chi a t=(StandardLinearRegularExtensionR8.special F n p).range⊔B F L d n lam hn hLang w p chi a t := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s,b,hb⟩ := exists_B_factor F L d n lam hn hLang w p hw chi a t ⟨x,hx⟩
    change x=StandardLinearRegularExtensionR8.special F n p s*b.val at hb
    rw [hb]
    exact ((StandardLinearRegularExtensionR8.special F n p).range⊔B F L d n lam hn hLang w p chi a t).mul_mem
      (Subgroup.mem_sup_left ⟨s,rfl⟩) (Subgroup.mem_sup_right b.property)
  · apply sup_le
    · rintro x ⟨s,rfl⟩
      refine ⟨?_,?_⟩
      · exact RegularCharacterSeriesSupplementR7.inner_character
          (SpecialLinearGroup (Fin n) F) (StandardLinearRegularExtensionR8.Extension F n p)
          (StandardLinearRegularExtensionR8.special F n p) (StandardLinearRegularExtensionR8.special_injective F n p)
          (StandardLinearRegularExtensionR8.action F n p) (StandardLinearRegularExtensionR8.special_conjugation F n p) s chi
      · exact Subgroup.mem_sup_left ⟨_,rfl⟩
    · intro x hx
      refine ⟨hx.1,?_⟩
      exact (sup_le (le_trans (Subgroup.map_le_range _ _) le_sup_left) le_sup_right) hx.2

end Feit.SourceLinearRegularCharacterCoverR8
