import Feit.ScalarLabelProjectiveCentralizerR6
import Feit.DiagonalEigenblockFactorsR6

/-! The original finite-torus label gives literal general-linear eigenblocks.
The full projective-centralizer preimage factors into one constructed scalar
permutation and those actual block matrices, including all empty blocks. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelEigenblockFactorsR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open FullProjectiveCentralizerR6 ProjectiveDiagonalCentralizerR6 WeightedScalarStabilizerR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)

def actualCentralizerEquiv : Subgroup.centralizer {matrix L phi d n lam} ≃*
    (∀ x : fixedTorus phi d, GeneralLinearGroup (Fin (weight L phi d n lam x.val)) L) :=
  DiagonalEigenblockFactorsR6.centralizerEquiv L (fixedTorus phi d)
    (fun x => weight L phi d n lam x.val) Subtype.val Subtype.val_injective

theorem actualCentralizerEquiv_apply (g : Subgroup.centralizer {matrix L phi d n lam})
    (x : fixedTorus phi d) (i j : Fin (weight L phi d n lam x.val)) :
    (actualCentralizerEquiv L phi d n lam g x).val i j=g.val.val ⟨x,i⟩ ⟨x,j⟩ := rfl

theorem full_centralizer_factor (hn : 0<n)
    (g : fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam)) :
    ∃ z : stabilizer (weight L phi d n lam),
      ∃ B : ∀x : fixedTorus phi d,GeneralLinearGroup (Fin (weight L phi d n lam x.val)) L,
        g.val=representative L (Index L phi d n lam) (eigenvalue L phi d n lam) z.val
          (by rw [multiplicity_fun_eq]; exact z.property) *
          DiagonalEigenblockFactorsR6.assembleUnit L (fixedTorus phi d)
            (fun x => weight L phi d n lam x.val) B := by
  letI := index_nonempty L phi d n lam hn
  obtain ⟨z,c,h⟩ := ProjectiveCentralizerCosetsR6.exists_representative_centralizer_factor
    L (Index L phi d n lam) (eigenvalue L phi d n lam) g
  have hz : z.val∈stabilizer (weight L phi d n lam) := by
    intro x
    calc
      weight L phi d n lam (z.val*x)=multiplicity L (Index L phi d n lam)
          (eigenvalue L phi d n lam) (z.val*x) := (multiplicity_eq L phi d n lam _).symm
      _ = multiplicity L (Index L phi d n lam) (eigenvalue L phi d n lam) x := z.property x
      _ = weight L phi d n lam x := multiplicity_eq L phi d n lam x
  refine ⟨⟨z.val,hz⟩,actualCentralizerEquiv L phi d n lam c,?_⟩
  have hc := congrArg Subtype.val (DiagonalEigenblockFactorsR6.assemble_factors L
    (fixedTorus phi d) (fun x => weight L phi d n lam x.val) Subtype.val Subtype.val_injective c)
  exact h.trans (congrArg (fun A => representative L (Index L phi d n lam)
    (eigenvalue L phi d n lam) z.val z.property*A) hc.symm)

end Feit.ScalarLabelEigenblockFactorsR6
