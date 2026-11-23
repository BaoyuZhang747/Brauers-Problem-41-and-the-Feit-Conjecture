import Feit.HallLittlewoodStableCoordinatesR6
import Feit.MultialphabetNormalizedBaseChangeR3

/-! Finite-variable stability in an unchanged actual multialphabet.
The map literally sets surplus variables to zero in every alphabet. In the
stable total-degree range it transports the actual normalized HL basis and
its coefficients. Only the existing local zero-adjoining input is used. -/

noncomputable section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.MultialphabetHLVariableStabilityR6
open MvPolynomial MultialphabetHallLittlewoodBasisR3
open MultialphabetSymmetricCoordinatesR3 MultialphabetNormalizedBaseChangeR3
open HallLittlewoodStableCoordinatesR6

variable {O R : Type*} [Fintype O] [DecidableEq O] [CommRing R]

def truncate (R : Type*) [CommRing R] (m n : ℕ) :
    MvPolynomial (O × Fin n) R →+* MvPolynomial (O × Fin m) R :=
  eval₂Hom C (fun p => if hp : p.2.val < m then X (p.1,⟨p.2.val,hp⟩) else 0)

@[simp] theorem truncate_C (m n : ℕ) (r : R) :
    truncate (O := O) R m n (C r) = C r := by simp [truncate]

@[simp] theorem truncate_X (m n : ℕ) (p : O × Fin n) :
    truncate R m n (X p) = if hp : p.2.val < m then X (p.1,⟨p.2.val,hp⟩) else 0 := by
  simp [truncate]

theorem truncate_rename (m n : ℕ) (o : O) (p : MvPolynomial (Fin n) R) :
    truncate R m n (rename (fun j => (o,j)) p) =
      rename (fun j => (o,j)) (HallLittlewoodAlphabetStabilityR6.zeroTruncate R m n p) := by
  have he : (truncate R m n).comp (rename (fun j => (o,j))).toRingHom =
      (rename (fun j => (o,j))).toRingHom.comp (HallLittlewoodAlphabetStabilityR6.zeroTruncate R m n) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      by_cases hi : i.val < m <;> simp [hi]
  exact RingHom.congr_fun he p

def indexEquiv (w : O → ℕ) (m n N : ℕ) (hNm : N ≤ m) (hmn : m ≤ n) :
    Index w n N ≃ Index w m N :=
  Equiv.sigmaCongrRight (fun k => Equiv.piCongrRight (fun o =>
    shapeEquiv m n (k.val o).val
      ((Nat.le_of_lt_succ (k.val o).isLt).trans hNm)
      ((Nat.le_of_lt_succ (k.val o).isLt).trans (hNm.trans hmn))))

@[simp] theorem indexEquiv_snd (w : O → ℕ) (m n N : ℕ) (hNm : N ≤ m) (hmn : m ≤ n)
    (i : Index w n N) (o : O) :
    (indexEquiv w m n N hNm hmn i).2 o =
      shapeEquiv m n (i.1.val o).val
        ((Nat.le_of_lt_succ (i.1.val o).isLt).trans hNm)
        ((Nat.le_of_lt_succ (i.1.val o).isLt).trans (hNm.trans hmn)) (i.2 o) := rfl

theorem indexEquiv_labels (w : O → ℕ) (m n N : ℕ) (hNm : N ≤ m) (hmn : m ≤ n)
    (i : Index w n N) :
    labels w m N (indexEquiv w m n N hNm hmn i) = labels w n N i := by
  funext o
  have hdm : (i.1.val o).val ≤ m := (Nat.le_of_lt_succ (i.1.val o).isLt).trans hNm
  have hdn : (i.1.val o).val ≤ n := hdm.trans hmn
  change PartitionShapeEquivalenceR3.diagram
    ((PartitionShapeEquivalenceR3.allEquiv m _ hdm).symm
      (PartitionShapeEquivalenceR3.allEquiv n _ hdn (i.2 o))) =
    PartitionShapeEquivalenceR3.diagram (i.2 o)
  exact congrArg Subtype.val ((PartitionShapeEquivalenceR3.allEquiv m _ hdm).apply_symm_apply
    (PartitionShapeEquivalenceR3.allEquiv n _ hdn (i.2 o)))

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (f : O → HallLittlewoodFractionR3.Coeff →+* R)
  (w : O → ℕ) (m n N : ℕ) (hNm : N ≤ m) (hmn : m ≤ n) (hw : ∀ o, 0 < w o)

include hs in
theorem truncate_basis (i : Index w n N) :
    truncate R m n ((basis h hb R f w n N hw i).val) =
      (basis h hb R f w m N hw (indexEquiv w m n N hNm hmn i)).val := by
  rw [basis_val, basis_val, map_prod]
  apply Finset.prod_congr rfl
  intro o _
  rw [truncate_rename]
  congr 1
  rw [indexEquiv_snd]
  simpa only [SpecializedHallLittlewoodBasisR3.basis_apply,
    SpecializedHallLittlewoodBasisR3.vector_val] using
    HallLittlewoodStableCoordinatesR6.zeroTruncate_basis h hb hs (f o) m n _ hmn
      ((Nat.le_of_lt_succ (i.1.val o).isLt).trans hNm) (i.2 o)

variable (g : ℚ →+* R) (Q : ℚ) (hQ : Q ≠ 0)

include hs in
theorem truncate_normalizedBasis (i : Index w n N) :
    truncate R m n ((normalizedBasis h hb g w n N hw Q hQ i).val) =
      (normalizedBasis h hb g w m N hw Q hQ (indexEquiv w m n N hNm hmn i)).val := by
  rw [normalizedBasis_apply, normalizedBasis_apply]
  change truncate R m n (g (CharacteristicBasisNormalizationR3.normalizingScalar w Q
      (labels w n N i)) • (orbitBasis h hb g w n N hw Q i).val) =
    g (CharacteristicBasisNormalizationR3.normalizingScalar w Q
      (labels w m N (indexEquiv w m n N hNm hmn i))) •
      (orbitBasis h hb g w m N hw Q (indexEquiv w m n N hNm hmn i)).val
  rw [indexEquiv_labels]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, truncate_C]
  congr 1
  exact truncate_basis h hb hs _ w m n N hNm hmn hw i

include hs in
theorem coefficients_truncate
    (p : space R w n N) (q : space R w m N)
    (hpq : truncate R m n p.val = q.val) (i : Index w n N) :
    (normalizedBasis h hb g w n N hw Q hQ).repr p i =
      (normalizedBasis h hb g w m N hw Q hQ).repr q (indexEquiv w m n N hNm hmn i) := by
  let e := indexEquiv w m n N hNm hmn
  let Bn := normalizedBasis h hb g w n N hw Q hQ
  let Bm := normalizedBasis h hb g w m N hw Q hQ
  have he := congrArg (fun v : space R w n N => truncate R m n v.val) (Bn.sum_repr p)
  simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul,
    map_sum, map_mul, truncate_C] at he
  simp only [Bn, truncate_normalizedBasis h hb hs w m n N hNm hmn hw g Q hQ] at he
  rw [hpq] at he
  have hq : (∑ b : Index w m N, (Bn.repr p (e.symm b)) • Bm b) = q := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
    rw [← e.sum_comp (fun b => C (Bn.repr p (e.symm b)) * (Bm b).val)]
    simpa only [Equiv.symm_apply_apply] using he
  have hc := congrArg (fun v : space R w m N => Bm.repr v (e i)) hq
  have hc' : (∑ b : Index w m N, (Finsupp.single b (Bn.repr p (e.symm b))) (e i)) =
      Bm.repr q (e i) := by
    simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] using hc
  rw [Finset.sum_eq_single (e i)] at hc'
  · simpa only [Finsupp.single_eq_same, Equiv.symm_apply_apply] using hc'
  · intro b _ hb
    exact Finsupp.single_eq_of_ne hb.symm
  · simp

end Feit.MultialphabetHLVariableStabilityR6
