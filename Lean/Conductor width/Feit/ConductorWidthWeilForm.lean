import Feit.ConductorWidthUnitaryHMatrix

/-! The literal six-dimensional prime-field symplectic space underlying
the rank-three Hermitian space. Its form is the trace of anti times the
Hermitian pairing; nondegeneracy and GU3-invariance are proved here. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary ConductorWidthUnitaryHeisenberg
open QuadraticFiniteFieldTraceOneR2 CenteredStandardUnitaryGroupR3

variable (q : ℕ) [Fact q.Prime]

abbrev Space := Fin 3 → QuadraticField q

def hermitian (v w : Space q) : QuadraticField q := ∑ i, frob q (v i) * w i

theorem hermitian_conjugate (v w : Space q) :
    frob q (hermitian q v w) = hermitian q w v := by
  simp only [hermitian, map_sum, map_mul, frob_frob]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cast_trace (a : QuadraticField q) :
    castF q (Algebra.trace (ZMod q) (QuadraticField q) a) = a + frob q a := by
  simpa only [sigma_apply] using
    trace_formula (ZMod q) (QuadraticField q) (quadratic_degree q) a

def symplectic : Space q →ₗ[ZMod q] Space q →ₗ[ZMod q] ZMod q where
  toFun v :=
    { toFun w := Algebra.trace (ZMod q) (QuadraticField q) (anti q * hermitian q v w)
      map_add' w w' := by
        simp only [hermitian, Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
      map_smul' c w := by
        change Algebra.trace (ZMod q) (QuadraticField q)
          (anti q * hermitian q v (c • w)) = c • _
        rw [show anti q * hermitian q v (c • w) = c • (anti q * hermitian q v w) by
          simp [hermitian, Fin.sum_univ_three, Algebra.smul_def]; ring, map_smul] }
  map_add' v v' := by
    apply LinearMap.ext
    intro w
    simp only [hermitian, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add,
      LinearMap.add_apply]
    rfl
  map_smul' c v := by
    apply LinearMap.ext
    intro w
    change Algebra.trace (ZMod q) (QuadraticField q)
      (anti q * hermitian q (c • v) w) = c • _
    rw [show anti q * hermitian q (c • v) w = c • (anti q * hermitian q v w) by
      simp [hermitian, Fin.sum_univ_three, Algebra.smul_def, -sigma_apply]; ring, map_smul]
    rfl

theorem symplectic_apply (v w : Space q) :
    symplectic q v w = Algebra.trace (ZMod q) (QuadraticField q)
      (anti q * hermitian q v w) := rfl

theorem symplectic_alternating (v : Space q) : symplectic q v v = 0 := by
  apply (castF q).injective
  rw [symplectic_apply, cast_trace, map_zero, map_mul, frob_anti, hermitian_conjugate]
  ring

theorem symplectic_neg_swap (v w : Space q) : symplectic q w v = -symplectic q v w := by
  have h := symplectic_alternating q (v + w)
  simp only [map_add, LinearMap.add_apply, symplectic_alternating, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Every nonzero vector pairs to one with an actual vector. -/
theorem symplectic_pair_one (v : Space q) (hv : v ≠ 0) :
    ∃ w : Space q, symplectic q v w = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  have ha : anti q * frob q (v i) ≠ 0 := mul_ne_zero (anti_ne_zero q)
    (by simpa only [map_zero] using (frob q).injective.ne hi)
  refine ⟨Pi.single i ((anti q * frob q (v i))⁻¹ * delta (ZMod q) (QuadraticField q)
    (quadratic_degree q)), ?_⟩
  rw [symplectic_apply]
  have he : anti q * hermitian q v (Pi.single i
      ((anti q * frob q (v i))⁻¹ * delta (ZMod q) (QuadraticField q) (quadratic_degree q))) =
      delta (ZMod q) (QuadraticField q) (quadratic_degree q) := by
    simp only [hermitian, Pi.single_apply, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, if_true]
    field_simp [anti_ne_zero q]
  rw [he, delta_trace]

theorem space_card : Nat.card (Space q) = q ^ 6 := by
  rw [Nat.card_fun, Nat.card_fin, GaloisField.card q 2 (by decide)]
  ring

theorem space_dimension : Module.finrank (ZMod q) (Space q) = 6 := by
  change Module.finrank (ZMod q) (Fin 3 → QuadraticField q) = 6
  rw [Module.finrank_pi_fintype]
  simp [quadratic_degree]

theorem hermitian_unitary (g : GU3 q) (v w : Space q) :
    hermitian q (g.val.val.mulVec v) (g.val.val.mulVec w) = hermitian q v w := by
  have hg := (mem_standardGU (ZMod q) (QuadraticField q) (quadratic_degree q) 3 _).mp g.property
  have hc (i j : Fin 3) :
      frob q (g.val.val 0 i) * g.val.val 0 j +
      frob q (g.val.val 1 i) * g.val.val 1 j +
      frob q (g.val.val 2 i) * g.val.val 2 j = (1 : Matrix (Fin 3) (Fin 3) (QuadraticField q)) i j := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, -sigma_apply]
      using congrArg (fun M : Matrix (Fin 3) (Fin 3) (QuadraticField q) => M i j) hg
  have h00 := hc 0 0; have h01 := hc 0 1; have h02 := hc 0 2
  have h10 := hc 1 0; have h11 := hc 1 1; have h12 := hc 1 2
  have h20 := hc 2 0; have h21 := hc 2 1; have h22 := hc 2 2
  norm_num [Matrix.one_apply, -sigma_apply] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  simp only [if_neg (by decide : (0 : Fin 3) ≠ 2)] at h02
  simp only [if_neg (by decide : (1 : Fin 3) ≠ 2)] at h12
  simp only [if_neg (by decide : (2 : Fin 3) ≠ 0)] at h20
  simp only [if_neg (by decide : (2 : Fin 3) ≠ 1)] at h21
  simp only [hermitian, Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_add, map_mul]
  linear_combination
    (frob q (v 0) * w 0) * h00 + (frob q (v 0) * w 1) * h01 +
    (frob q (v 0) * w 2) * h02 + (frob q (v 1) * w 0) * h10 +
    (frob q (v 1) * w 1) * h11 + (frob q (v 1) * w 2) * h12 +
    (frob q (v 2) * w 0) * h20 + (frob q (v 2) * w 1) * h21 +
    (frob q (v 2) * w 2) * h22

theorem symplectic_unitary (g : GU3 q) (v w : Space q) :
    symplectic q (g.val.val.mulVec v) (g.val.val.mulVec w) = symplectic q v w := by
  simp only [symplectic_apply, hermitian_unitary]

end Feit.ConductorWidthWeil
