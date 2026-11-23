import Feit.QuadraticUnitaryGraphCoordinatesR7
import Feit.SourceUnitaryPreferredActionsR7

/-! The original SAME-h corrected graph acts on actual quadratic tensor GU
points over every commutative splitting-field algebra. Its source coordinate
square is the literal original permutation followed by inverse transpose.
Neither the conjugator nor the comparison is a caller-supplied premise. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryTensorGraphR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 SourceUnitaryFixedReindexR6
open CenteredStandardUnitaryGroupR3
open QuadraticUnitaryOriginalPointsR7
open MatrixPermutationConjugationR3 GeneralLinearCorrectedGraphR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

local notation "J" => Index L (inverseFrobenius F L) d n lam

def mappedSolution : GeneralLinearGroup (Fin n) A :=
  GeneralLinearGroup.map (algebraMap L A) (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)

def reindexA : GeneralLinearGroup J A ≃* GeneralLinearGroup (Fin n) A :=
  Units.mapEquiv (Matrix.reindexRingEquiv A (indexEquiv F L d n lam)).toMulEquiv

def forward : GeneralLinearGroup J A ≃* GeneralLinearGroup (Fin n) A :=
  (reindexA F L d n lam A).trans (MulAut.conj (mappedSolution F L d n lam hn hLang A))

def coordinates : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A ≃* GeneralLinearGroup J A :=
  (QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A).trans
    (forward F L d n lam hn hLang A).symm

theorem forward_apply (g : GeneralLinearGroup J A) :
    forward F L d n lam hn hLang A g=
      mappedSolution F L d n lam hn hLang A*reindexA F L d n lam A g*
        (mappedSolution F L d n lam hn hLang A)⁻¹ := rfl

theorem coordinates_apply (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    coordinates F L d n lam hn hLang K hquad e A g=
      (reindexA F L d n lam A).symm
        ((mappedSolution F L d n lam hn hLang A)⁻¹*
          QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A g*
            mappedSolution F L d n lam hn hLang A) := rfl

theorem forward_coordinates (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    forward F L d n lam hn hLang A (coordinates F L d n lam hn hLang K hquad e A g)=
      QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A g :=
  (forward F L d n lam hn hLang A).apply_symm_apply _

def innerPoint : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A :=
  baseChangeGU F K hquad n A
    (SourceUnitaryPreferredActionsR7.graphInner F L d n lam hn hLang K hquad e z hgraph)

def graphAction : MulAut (QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :=
  MulAut.conj (innerPoint F L d n lam hn hLang K hquad e z hgraph A)*
    QuadraticUnitaryGraphCoordinatesR7.action (Fin n) F K hquad A

theorem reindex_map_permutation (q : Equiv.Perm J) :
    GeneralLinearGroup.map (algebraMap L A) (reindexGL F L d n lam (permutationUnit L q))=
      reindexA F L d n lam A (permutationUnit A q) := by
  apply Units.ext
  ext i j
  change (algebraMap L A) ((permutationUnit L q).val
    ((indexEquiv F L d n lam).symm i) ((indexEquiv F L d n lam).symm j))=
      (permutationUnit A q).val ((indexEquiv F L d n lam).symm i) ((indexEquiv F L d n lam).symm j)
  simp only [permutationUnit_apply]
  split_ifs <;> simp only [map_one,map_zero]

theorem innerPoint_coordinate :
    QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A
      (innerPoint F L d n lam hn hLang K hquad e z hgraph A)=
        LangCorrectedActionRecognitionR7.conjugator
          (mappedSolution F L d n lam hn hLang A)
          (reindexA F L d n lam A (permutationUnit A
            (ScalarLabelGraphPermutationR6.permutation L (inverseFrobenius F L) d n lam z.val hgraph)))
          (inverseTranspose (Fin n) A) := by
  have hh := SourceUnitaryLangWordR7.innerElement_embedding F L d n lam hn hLang K hquad e
    (ScalarLabelGraphPermutationR6.permutation L (inverseFrobenius F L) d n lam z.val hgraph)
    (SourceUnitaryPreferredActionsR7.graphPermutation_commute F L d n lam z hgraph)
    (RingEquiv.refl L) true
  have hc := congrArg (GeneralLinearGroup.map (algebraMap L A)) hh
  change GeneralLinearGroup.map (algebraMap L A)
    (FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (SourceUnitaryPreferredActionsR7.graphInner F L d n lam hn hLang K hquad e z hgraph).val)=
      GeneralLinearGroup.map (algebraMap L A)
        (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang*
          reindexGL F L d n lam (permutationUnit L
            (ScalarLabelGraphPermutationR6.permutation L (inverseFrobenius F L) d n lam z.val hgraph))*
              (inverseTranspose (Fin n) L (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang))⁻¹) at hc
  rw [map_mul,map_mul,map_inv,reindex_map_permutation,
    SplitUnitaryNaturalityR7.inverseTranspose_natural] at hc
  exact (original_coordinate F K hquad n A L e _).trans hc

theorem graphAction_coordinate (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A
      (graphAction F L d n lam hn hLang K hquad e z hgraph A g)=
        QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A
          (innerPoint F L d n lam hn hLang K hquad e z hgraph A)*
        inverseTranspose (Fin n) A (QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A g)*
        (QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A
          (innerPoint F L d n lam hn hLang K hquad e z hgraph A))⁻¹ := by
  change QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A
    (innerPoint F L d n lam hn hLang K hquad e z hgraph A*
      QuadraticUnitaryGraphCoordinatesR7.action (Fin n) F K hquad A g*
        (innerPoint F L d n lam hn hLang K hquad e z hgraph A)⁻¹)=_
  rw [map_mul,map_mul,map_inv,QuadraticUnitaryGraphCoordinatesR7.equiv_action]

theorem reindex_inverseTranspose (g : GeneralLinearGroup J A) :
    reindexA F L d n lam A (inverseTranspose J A g)=
      inverseTranspose (Fin n) A (reindexA F L d n lam A g) := by
  apply Units.ext
  rfl

theorem forward_corrected (q : Equiv.Perm J) (g : GeneralLinearGroup J A) :
    forward F L d n lam hn hLang A (corrected J A q g)=
      LangCorrectedActionRecognitionR7.conjugator (mappedSolution F L d n lam hn hLang A)
        (reindexA F L d n lam A (permutationUnit A q)) (inverseTranspose (Fin n) A)*
        inverseTranspose (Fin n) A (forward F L d n lam hn hLang A g)*
      (LangCorrectedActionRecognitionR7.conjugator (mappedSolution F L d n lam hn hLang A)
        (reindexA F L d n lam A (permutationUnit A q)) (inverseTranspose (Fin n) A))⁻¹ := by
  have hc : (mappedSolution F L d n lam hn hLang A)⁻¹*
      forward F L d n lam hn hLang A g*mappedSolution F L d n lam hn hLang A=
        reindexA F L d n lam A g := by
    rw [forward_apply]
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  have ht := LangCorrectedActionRecognitionR7.transported_apply
    (mappedSolution F L d n lam hn hLang A)
    (reindexA F L d n lam A (permutationUnit A q)) (inverseTranspose (Fin n) A)
    (forward F L d n lam hn hLang A g)
  rw [hc] at ht
  rw [forward_apply,corrected_conjugation,map_mul,map_mul,map_inv,reindex_inverseTranspose]
  exact ht

theorem graph_square (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    coordinates F L d n lam hn hLang K hquad e A
      (graphAction F L d n lam hn hLang K hquad e z hgraph A g)=
        corrected J A (ScalarLabelGraphPermutationR6.permutation L (inverseFrobenius F L) d n lam z.val hgraph)
          (coordinates F L d n lam hn hLang K hquad e A g) := by
  apply (forward F L d n lam hn hLang A).injective
  rw [forward_coordinates,graphAction_coordinate,innerPoint_coordinate,
    forward_corrected,forward_coordinates]

variable (B : Type) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]
  (f : A →ₐ[L] B)

theorem graphAction_natural (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L A B f
      (graphAction F L d n lam hn hLang K hquad e z hgraph A g)=
        graphAction F L d n lam hn hLang K hquad e z hgraph B
          (QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L A B f g) := by
  change QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L A B f
    (innerPoint F L d n lam hn hLang K hquad e z hgraph A*
      QuadraticUnitaryGraphCoordinatesR7.action (Fin n) F K hquad A g*
        (innerPoint F L d n lam hn hLang K hquad e z hgraph A)⁻¹)=_
  rw [map_mul,map_mul,map_inv,QuadraticUnitaryGraphCoordinatesR7.action_natural]
  have hi := baseChangeGU_natural F K hquad n A L B f
    (SourceUnitaryPreferredActionsR7.graphInner F L d n lam hn hLang K hquad e z hgraph)
  change QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L A B f
    (innerPoint F L d n lam hn hLang K hquad e z hgraph A)=
      innerPoint F L d n lam hn hLang K hquad e z hgraph B at hi
  rw [hi]
  rfl

end Feit.SourceUnitaryTensorGraphR7
