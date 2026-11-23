import Feit.ConductorWidthUnitaryTrace
import Feit.ConductorWidthUnitaryEntryB

/-! The original standard Hermitian norm takes values in the original
prime field, is invariant under the actual GU3 action, and represents
every base-field value on a nonzero vector. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitary
open ConductorWidthUnitaryHeisenberg CenteredStandardUnitaryGroupR3

variable (q : ℕ) [Fact q.Prime]

def standardValue (v : NaturalSpace q) : QuadraticField q :=
  ∑ i : Fin 3, frob q (v i) * v i

theorem standardValue_fixed (v : NaturalSpace q) :
    frob q (standardValue q v) = standardValue q v := by
  simp only [standardValue, map_sum, map_mul, frob_frob]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem standardValue_mem_range (v : NaturalSpace q) :
    standardValue q v ∈ Set.range (algebraMap (ZMod q) (QuadraticField q)) :=
  QuadraticFrobeniusDescentR2.fixed_mem_range _ _ (quadratic_degree q) _
    (standardValue_fixed q v)

def vectorNorm (v : NaturalSpace q) : ZMod q := (standardValue_mem_range q v).choose

theorem vectorNorm_spec (v : NaturalSpace q) :
    algebraMap (ZMod q) (QuadraticField q) (vectorNorm q v) = standardValue q v :=
  (standardValue_mem_range q v).choose_spec

@[simp] theorem standardValue_zero : standardValue q 0 = 0 := by
  simp [standardValue]

@[simp] theorem vectorNorm_zero : vectorNorm q 0 = 0 := by
  apply (algebraMap (ZMod q) (QuadraticField q)).injective
  rw [vectorNorm_spec, standardValue_zero, map_zero]

theorem standardValue_operator (g : GU3 q) (v : NaturalSpace q) :
    standardValue q (operator q g v) = standardValue q v := by
  have hg := (mem_standardGU (ZMod q) (QuadraticField q) (quadratic_degree q) 3 g.val).mp g.property
  change (g.val.val.map (frob q)).transpose * g.val.val = 1 at hg
  change dotProduct (fun i => frob q (g.val.val.mulVec v i)) (g.val.val.mulVec v) =
    dotProduct (fun i => frob q (v i)) v
  have hm : (fun i => frob q (g.val.val.mulVec v i)) =
      (g.val.val.map (frob q)).mulVec (fun i => frob q (v i)) := by
    funext i
    exact RingHom.map_mulVec (frob q).toRingHom _ _ i
  rw [hm, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]

theorem vectorNorm_operator (g : GU3 q) (v : NaturalSpace q) :
    vectorNorm q (operator q g v) = vectorNorm q v := by
  apply (algebraMap (ZMod q) (QuadraticField q)).injective
  rw [vectorNorm_spec, vectorNorm_spec, standardValue_operator]

theorem exists_nonzero_vectorNorm (a : ZMod q) :
    ∃ v : NaturalSpace q, v ≠ 0 ∧ vectorNorm q v = a := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨b, hb⟩ := exists_norm_of_fixed q (-1) (by rw [map_neg, map_one])
    refine ⟨![b, 1, 0], ?_, ?_⟩
    · intro he
      exact one_ne_zero (congrFun he 1)
    · apply (algebraMap (ZMod q) (QuadraticField q)).injective
      rw [vectorNorm_spec, map_zero]
      simp [standardValue, Fin.sum_univ_three, hb, -QuadraticFiniteFieldTraceOneR2.sigma_apply]
  · obtain ⟨b, hb⟩ := exists_norm_of_fixed q (algebraMap (ZMod q) (QuadraticField q) a)
      ((frob q).commutes a)
    refine ⟨![b, 0, 0], ?_, ?_⟩
    · intro he
      have hz : b = 0 := congrFun he 0
      apply ha
      apply (algebraMap (ZMod q) (QuadraticField q)).injective
      simpa [hz] using hb.symm
    · apply (algebraMap (ZMod q) (QuadraticField q)).injective
      rw [vectorNorm_spec]
      simpa [standardValue, Fin.sum_univ_three] using hb

end Feit.ConductorWidthUnitary
