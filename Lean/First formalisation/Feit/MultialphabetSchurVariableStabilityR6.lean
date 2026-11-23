import Feit.MultialphabetHLVariableStabilityR6
import Feit.FiniteSchurAlphabetStabilityR6
import Feit.MultialphabetSchurBasisR6

/-! Genuine finite-variable stability of the actual multialphabet Schur
basis and coordinates. The map sets surplus variables to zero. Its Schur
identity is proved from Jacobi--Trudi, without a new stability or coefficient
input. Applications must still identify their actual polynomials. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MultialphabetSchurVariableStabilityR6
open MvPolynomial MultialphabetSchurBasisR6 MultialphabetSymmetricCoordinatesR3
open MultialphabetHLVariableStabilityR6 HallLittlewoodStableCoordinatesR6
open FiniteSchurHomogeneityR3 PartitionShapeEquivalenceR3

variable {O R : Type*} [Fintype O] [DecidableEq O] [Field R]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (w : O → ℕ) (m n N : ℕ) (hNm : N≤m) (hmn : m≤n) (hw : ∀o,0<w o)

theorem truncate_basis (i : Index w n N) :
    truncate R m n ((basis h hb ht R w n N hw i).val) =
      (basis h hb ht R w m N hw (indexEquiv w m n N hNm hmn i)).val := by
  rw [basis_val,basis_val,map_prod]
  apply Finset.prod_congr rfl
  intro o _
  rw [truncate_rename]
  congr 1
  have hd : (i.1.val o).val≤m := (Nat.le_of_lt_succ (i.1.val o).isLt).trans hNm
  change HallLittlewoodAlphabetStabilityR6.zeroTruncate R m n
      (schurVector R n _ (i.2 o)).val =
    (schurVector R m _ ((allEquiv m _ hd).symm
      (allEquiv n _ (hd.trans hmn) (i.2 o)))).val
  simpa only [Equiv.symm_apply_apply] using
    FiniteSchurAlphabetStabilityR6.zeroTruncate_schurVector R m n _ hd hmn
      (allEquiv n _ (hd.trans hmn) (i.2 o))

theorem coefficients_truncate (p : space R w n N) (q : space R w m N)
    (hpq : truncate R m n p.val=q.val) (i : Index w n N) :
    (basis h hb ht R w n N hw).repr p i =
      (basis h hb ht R w m N hw).repr q (indexEquiv w m n N hNm hmn i) := by
  let e := indexEquiv w m n N hNm hmn
  let Bn := basis h hb ht R w n N hw
  let Bm := basis h hb ht R w m N hw
  have he := congrArg (fun v : space R w n N => truncate R m n v.val) (Bn.sum_repr p)
  simp only [Submodule.coe_sum,Submodule.coe_smul,MvPolynomial.smul_eq_C_mul,
    map_sum,map_mul,truncate_C] at he
  simp only [Bn,truncate_basis h hb ht w m n N hNm hmn hw] at he
  rw [hpq] at he
  have hq : (∑b:Index w m N,(Bn.repr p (e.symm b)) • Bm b)=q := by
    apply Subtype.ext
    simp only [Submodule.coe_sum,Submodule.coe_smul,MvPolynomial.smul_eq_C_mul]
    rw [← e.sum_comp (fun b => C (Bn.repr p (e.symm b)) * (Bm b).val)]
    simpa only [Equiv.symm_apply_apply] using he
  have hc := congrArg (fun v : space R w m N => Bm.repr v (e i)) hq
  have hc' : (∑b:Index w m N,(Finsupp.single b (Bn.repr p (e.symm b))) (e i))=
      Bm.repr q (e i) := by
    simpa [map_sum,map_smul,Module.Basis.repr_self,Finsupp.sum_apply,
      Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul] using hc
  rw [Finset.sum_eq_single (e i)] at hc'
  · simpa only [Finsupp.single_eq_same,Equiv.symm_apply_apply] using hc'
  · intro b _ hb
    exact Finsupp.single_eq_of_ne hb.symm
  · simp

end Feit.MultialphabetSchurVariableStabilityR6
