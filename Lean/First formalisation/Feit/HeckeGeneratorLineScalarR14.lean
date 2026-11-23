import Feit.HeckeCoxeterBasisConsequencesR2

/-! The scalar on a transported normalized generator line is one, from
the actual quadratic relations and two distinct Coxeter-basis coordinates.
The nonzero parameter must differ from one. Positivity alone is not used
as a substitute for that condition. No support transport is assumed proved. -/

noncomputable section
namespace Feit.HeckeGeneratorLineScalarR14

theorem scalar_eq_one {K A I : Type*} [Field K] [Ring A] [Algebra K A]
    (b : Module.Basis I K A) (i j : I) (hij : i ≠ j) (hi : b i = 1)
    (q c : K) (hq : q ≠ 0) (hq1 : q ≠ 1)
    (ht : b j * b j = (q - 1) • b j + q • (1 : A))
    (hc : (c • b j) * (c • b j) = (q - 1) • (c • b j) + q • (1 : A)) :
    c = 1 := by
  classical
  have h : (c * c) • (b j * b j) = ((q - 1) * c) • b j + q • (1 : A) := by
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul] using hc
  rw [ht, smul_add, smul_smul, smul_smul, ← hi] at h
  have h0 := congrArg (fun x => b.repr x i) h
  have h1 := congrArg (fun x => b.repr x j) h
  simp [hij, Ne.symm hij] at h0 h1
  have hc2 : c * c = 1 := mul_right_cancel₀ hq (by simpa using h0)
  rw [hc2, one_mul] at h1
  exact (mul_left_cancel₀ (sub_ne_zero.mpr hq1) (by simpa using h1)).symm

open CoxeterHeckePresentationR2 HeckeCoxeterBasisConsequencesR2

/-- The literal generator in the original presented algebra, with the
same parameter on source and target support lines. The supplied reduced
word basis is the existing Coxeter-basis datum, not a new input. -/
theorem generator_line_scalar {K I W : Type*} [Field K] [Group W]
    (M : CoxeterMatrix I) (cs : CoxeterSystem M W) (q : I → K)
    (b : Module.Basis W K (CoxeterHeckePresentationR2.Algebra K M q))
    (hred : ∀ w, cs.IsReduced w → b (cs.wordProd w) = word (generator K M q) w)
    (f : CoxeterHeckePresentationR2.Algebra K M q →ₐ[K]
      CoxeterHeckePresentationR2.Algebra K M q)
    (i j : I) (c : K) (hparam : q i = q j) (hq : q j ≠ 0) (hq1 : q j ≠ 1)
    (hline : f (generator K M q i) = c • generator K M q j) : c = 1 := by
  have hs : (1 : W) ≠ cs.simple j := by
    intro h
    have hl := congrArg cs.length h
    simpa using hl
  have hquad (k : I) : generator K M q k * generator K M q k =
      (q k - 1) • generator K M q k + q k • (1 : CoxeterHeckePresentationR2.Algebra K M q) := by
    simpa only [_root_.Algebra.smul_def, map_sub, map_one, mul_one] using generator_sq K M q k
  have hc := congrArg f (hquad i)
  simp only [map_mul, map_add, map_smul, map_one, hline, hparam] at hc
  apply scalar_eq_one b 1 (cs.simple j) hs (basis_one cs q b hred) (q j) c hq hq1
  · simpa only [basis_simple cs q b hred] using hquad j
  · simpa only [basis_simple cs q b hred] using hc

end Feit.HeckeGeneratorLineScalarR14
