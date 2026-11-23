import Feit.CoxeterHeckeAtOneR25
import Feit.QuadraticMatrixSpecializationCountR25
import Mathlib.RepresentationTheory.Character

/-! Residue representation of the SAME integral Hecke matrices over a domain.
The actual quadratic and braid relations construct the parameter-one action.
Each determinant and residue trace use one derived count; no simple residue
or character label is assumed. -/
noncomputable section
namespace Feit.HeckeResidueRepresentationR27
open CoxeterHeckePresentationR2

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (O : Type*) [CommRing O] [IsDomain O]
  (q : B → O) (ε : O →+* ℂ) (hε : ∀ i, ε (q i) = 1) (n : ℕ)
  (A : CoxeterHeckePresentationR2.Algebra O M q →ₐ[O]
    Matrix (Fin n) (Fin n) O)

include hε in
/-- Literal specialization and one determinant/trace count for each generator. -/
theorem exists_residue_representation :
    ∃ Rbar : Representation ℂ W (Fin n → ℂ),
      (∀ i, Rbar (cs.simple i) = Matrix.toLinAlgEquiv'
        ((A (generator O M q i)).map ε)) ∧
      ∀ i, ∃ c ≤ n,
        (A (generator O M q i)).det = (-1 : O) ^ (n - c) * (q i) ^ c ∧
        (2 : ℂ) * (c : ℂ) = (n : ℂ) + Rbar.character (cs.simple i) := by
  classical
  let F : Matrix (Fin n) (Fin n) O →+* Matrix (Fin n) (Fin n) ℂ := ε.mapMatrix
  let P : B → Matrix (Fin n) (Fin n) ℂ := fun i => F (A (generator O M q i))
  have hquad (i : B) :
      (A (generator O M q i) - q i • 1) * (A (generator O M q i) + 1) = 0 := by
    have hs : A (algebraMap O _ (q i)) = q i • (1 : Matrix (Fin n) (Fin n) O) :=
      (A.commutes (q i)).trans (Algebra.algebraMap_eq_smul_one (q i))
    have h := congrArg A (quadratic O M q i)
    have hm : (A (generator O M q i) -
        A (algebraMap O (CoxeterHeckePresentationR2.Algebra O M q) (q i))) *
          (A (generator O M q i) + 1) = 0 := by
      simpa only [map_mul, map_sub, map_add, map_one, map_zero] using h
    exact (congrArg (fun z : Matrix (Fin n) (Fin n) O =>
      (A (generator O M q i) - z) * (A (generator O M q i) + 1)) hs.symm).trans hm
  have hscalar (i : B) : F (q i • 1) = 1 := by
    change (q i • (1 : Matrix (Fin n) (Fin n) O)).map ε = 1
    ext j k
    by_cases hjk : j = k <;>
      simp [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hjk, hε]
  have hq1 (i : B) :
      (P i - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) 1) * (P i + 1) = 0 := by
    have h := congrArg F (hquad i)
    simpa only [map_mul, map_sub, map_add, map_one, map_zero, hscalar, P] using h
  have hb (i j : B) :
      word P (CoxeterSystem.braidWord M i j) =
        word P (CoxeterSystem.braidWord M j i) := by
    have h := congrArg (fun x => F (A x)) (braid O M q i j)
    simpa only [word, map_list_prod, List.map_map, Function.comp_def, P] using h
  let E : CoxeterHeckePresentationR2.Algebra ℂ M (fun _ => 1) →ₐ[ℂ]
      Matrix (Fin n) (Fin n) ℂ := evaluate ℂ M (fun _ => 1) P hq1 hb
  let Rbar : Representation ℂ W (Fin n → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ]
      Module.End ℂ (Fin n → ℂ)).toMonoidHom.comp
        (E.toMonoidHom.comp (CoxeterHeckeAtOneR25.groupToHecke ℂ cs))
  have hR (i : B) : Rbar (cs.simple i) = Matrix.toLinAlgEquiv' (P i) := by
    change Matrix.toLinAlgEquiv'
      (E (CoxeterHeckeAtOneR25.groupToHecke ℂ cs (cs.simple i))) = _
    rw [CoxeterHeckeAtOneR25.groupToHecke_simple]
    exact congrArg (fun N : Matrix (Fin n) (Fin n) ℂ => Matrix.toLinAlgEquiv' N)
      (evaluate_generator ℂ M (fun _ => 1) P hq1 hb i)
  have hχ (i : B) : Rbar.character (cs.simple i) = (P i).trace := by
    rw [Representation.character, hR]
    exact Matrix.trace_toLin'_eq (P i)
  refine ⟨Rbar, hR, ?_⟩
  intro i
  obtain ⟨c, hc, hd, ht⟩ := QuadraticMatrixSpecializationCountR25.specialization_count
    (S := ℂ) (A (generator O M q i)) (q i) (hquad i)
  refine ⟨c, by simpa only [Fintype.card_fin] using hc,
    by simpa only [Fintype.card_fin] using hd, ?_⟩
  have htrace : ((A (generator O M q i)).map ε).trace = (P i).trace := rfl
  have hct : (2 : ℂ) * (c : ℂ) = (n : ℂ) + ((A (generator O M q i)).map ε).trace := by
    simpa only [Fintype.card_fin] using ht ε (hε i)
  exact hct.trans (congrArg (fun z : ℂ => (n : ℂ) + z)
    (htrace.trans (hχ i).symm))

end Feit.HeckeResidueRepresentationR27
