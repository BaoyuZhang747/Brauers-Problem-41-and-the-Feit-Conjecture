import Feit.SpecialLinearUnipotentGenerationR3

/-! The six ordered off-diagonal root positions, with their literal field
parameters, give canonical generators of SL3. Generation uses only the
already proved two-coordinate diagonal factorization and the existing
diagonal/transvection induction. No chosen gen, generation outcome or
subsystem/ambient-group identification is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.SL3CanonicalTransvectionGenerationR55

open Matrix Matrix.SpecialLinearGroup

abbrev RootIndex := {ij : Fin 3 × Fin 3 // ij.1 ≠ ij.2}

variable (K : Type*) [Field K]

def generator (x : RootIndex × K) : Matrix.SpecialLinearGroup (Fin 3) K :=
  transvection x.1.property x.2

theorem generator_unipotent (x : RootIndex × K) :
    IsNilpotent ((generator K x : Matrix (Fin 3) (Fin 3) K) - 1) :=
  SpecialLinearUnipotentGenerationR3.transvection_unipotent
    x.1.val.1 x.1.val.2 x.1.property x.2

theorem closure_range_generator :
    Subgroup.closure (Set.range (generator K)) = ⊤ := by
  let H := Subgroup.closure (Set.range (generator K))
  have ht (i j : Fin 3) (h : i ≠ j) (a : K) : transvection h a ∈ H := by
    apply Subgroup.subset_closure
    exact ⟨(⟨(i, j), h⟩, a), rfl⟩
  apply top_unique
  intro g _
  apply diagonal_transvection_induction' (fun x => x ∈ H) g
  · intro i j h a ha
    rw [SpecialLinearUnipotentGenerationR3.diag2n_transvections i j h a ha]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem
      (ht i j h a) (ht j i h.symm (-a⁻¹))) (ht i j h a))
      (ht i j h (-1))) (ht j i h.symm 1)) (ht i j h (-1))
  · exact ht
  · exact fun _ _ => H.mul_mem

end Feit.SL3CanonicalTransvectionGenerationR55
