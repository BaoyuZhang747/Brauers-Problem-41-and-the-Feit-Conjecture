import Feit.HeckeCoxeterBasisConsequencesR2
import Feit.RationalWeightedRegularR2

/-! Semisimplicity of the literal positive rational Coxeter-Hecke quotient,
given a genuine Coxeter basis identified with products on reduced words.
The weighted coefficient identity is proved from the actual ascent/descent
multiplication formulas. Positive weights, real scalar extension, the
rescaled faithful regular action and its adjoint-closed image are derived.

Existence of the reduced-word basis remains an explicit input here. No
cellular or splitting conclusion is supplied by this bounded theorem.
-/

noncomputable section
namespace Feit.PositiveCoxeterRegularR2
open CoxeterHeckePresentationR2 HeckeCoxeterBasisConsequencesR2

variable {ι W : Type*} [Group W] [Fintype W] [DecidableEq W]
variable {M : CoxeterMatrix ι} (cs : CoxeterSystem M W) (q : ι → ℚ)
variable (b : Module.Basis W ℚ (CoxeterHeckePresentationR2.Algebra ℚ M q))
variable (hred : ∀ ω, cs.IsReduced ω → b (cs.wordProd ω) = word (generator ℚ M q) ω)
variable (hbraid : ∀ i j, word q (CoxeterSystem.braidWord M i j) =
  word q (CoxeterSystem.braidWord M j i))

include cs b hred hbraid

omit [Fintype W] in
theorem generator_weighted_coefficient (i : ι) (u v : W) :
    weight q b hbraid u * b.repr (generator ℚ M q i * b v) u =
      weight q b hbraid v * b.repr (generator ℚ M q i * b u) v := by
  by_cases huv : u = v
  · subst u; rfl
  by_cases hpair : u = cs.simple i * v
  · subst u
    have hv : v ≠ cs.simple i * v := Ne.symm huv
    rcases cs.length_simple_mul v i with h | h
    · have hopp : cs.length (cs.simple i * (cs.simple i * v)) + 1 =
          cs.length (cs.simple i * v) := by
        rw [cs.simple_mul_simple_cancel_left]
        exact h.symm
      rw [generator_mul_basis_of_ascent cs q b hred i v h,
        generator_mul_basis_of_descent cs q b hred i (cs.simple i * v) hopp,
        weight_ascent cs q b hred hbraid i v h]
      simp [cs.simple_mul_simple_cancel_left, hv, mul_comm]
    · have hopp : cs.length (cs.simple i * (cs.simple i * v)) =
          cs.length (cs.simple i * v) + 1 := by
        rw [cs.simple_mul_simple_cancel_left]
        exact h.symm
      have hw := weight_ascent cs q b hred hbraid i (cs.simple i * v) hopp
      rw [cs.simple_mul_simple_cancel_left] at hw
      rw [generator_mul_basis_of_descent cs q b hred i v h,
        generator_mul_basis_of_ascent cs q b hred i (cs.simple i * v) hopp, hw]
      simp [cs.simple_mul_simple_cancel_left, huv, mul_comm]
  · have hpair' : v ≠ cs.simple i * u := by
      intro h
      apply hpair
      rw [h, cs.simple_mul_simple_cancel_left]
    rw [generator_mul_basis cs q b hred i v, generator_mul_basis cs q b hred i u]
    split_ifs <;> simp [huv, Ne.symm huv, hpair, hpair']

theorem isSemisimple (hq : ∀ i, 0 < q i) :
    IsSemisimpleRing (CoxeterHeckePresentationR2.Algebra ℚ M q) := by
  exact RationalWeightedRegularR2.isSemisimple_of_weighted_generators b
    (weight q b hbraid) (weight_pos cs q b hred hbraid hq)
    (generator ℚ M q) (adjoin_generators ℚ M q)
    (generator_weighted_coefficient cs q b hred hbraid)

end Feit.PositiveCoxeterRegularR2
