import Feit.CoxeterHeckePresentationR2
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! Consequences of a genuine reduced-word basis of the literal quotient.
The basis is explicit auxiliary data here; its existence is not asserted.
Only its equality with generator products on actual reduced words is used.
The displayed ascent and descent formulas, scalar weight, product formula,
positivity and weight recurrence are then derived. In particular positive
weights and independence from the reduced word are not extra hypotheses.
-/

noncomputable section
namespace Feit.HeckeCoxeterBasisConsequencesR2
open CoxeterHeckePresentationR2

variable {R ι W : Type*} [CommRing R] [Group W]
variable {M : CoxeterMatrix ι} (cs : CoxeterSystem M W) (q : ι → R)
variable (b : Module.Basis W R (CoxeterHeckePresentationR2.Algebra R M q))
variable (hred : ∀ ω, cs.IsReduced ω → b (cs.wordProd ω) = word (generator R M q) ω)

include hred

theorem basis_one : b 1 = 1 := by
  simpa using hred [] (by simp [CoxeterSystem.IsReduced])

theorem basis_simple (i : ι) : b (cs.simple i) = generator R M q i := by
  simpa [word] using hred [i] (by simp [CoxeterSystem.IsReduced])

theorem generator_mul_basis_of_ascent (i : ι) (w : W)
    (h : cs.length (cs.simple i * w) = cs.length w + 1) :
    generator R M q i * b w = b (cs.simple i * w) := by
  obtain ⟨ω, hω, hw⟩ := cs.exists_isReduced w
  have hc : cs.IsReduced (i :: ω) := by
    unfold CoxeterSystem.IsReduced
    rw [CoxeterSystem.wordProd_cons, ← hw, List.length_cons, h, hw, hω.eq]
  calc
    generator R M q i * b w = word (generator R M q) (i :: ω) := by
      rw [hw, hred ω hω, word_cons]
    _ = b (cs.wordProd (i :: ω)) := (hred _ hc).symm
    _ = b (cs.simple i * w) := by rw [CoxeterSystem.wordProd_cons, ← hw]

theorem generator_mul_basis_of_descent (i : ι) (w : W)
    (h : cs.length (cs.simple i * w) + 1 = cs.length w) :
    generator R M q i * b w = q i • b (cs.simple i * w) + (q i - 1) • b w := by
  have h' : cs.length (cs.simple i * (cs.simple i * w)) =
      cs.length (cs.simple i * w) + 1 := by
    rw [cs.simple_mul_simple_cancel_left]
    exact h.symm
  have hb : generator R M q i * b (cs.simple i * w) = b w := by
    simpa using generator_mul_basis_of_ascent cs q b hred i (cs.simple i * w) h'
  calc
    generator R M q i * b w =
        (generator R M q i * generator R M q i) * b (cs.simple i * w) := by
      rw [mul_assoc, hb]
    _ = q i • b (cs.simple i * w) + (q i - 1) • b w := by
      rw [generator_sq, add_mul, mul_assoc, hb]
      simp only [_root_.Algebra.smul_def, map_sub, map_one]
      exact add_comm _ _

theorem generator_mul_basis (i : ι) (w : W) :
    generator R M q i * b w =
      if cs.length w < cs.length (cs.simple i * w) then b (cs.simple i * w)
      else q i • b (cs.simple i * w) + (q i - 1) • b w := by
  rcases cs.length_simple_mul w i with h | h
  · rw [if_pos (by omega)]
    exact generator_mul_basis_of_ascent cs q b hred i w h
  · rw [if_neg (by omega)]
    exact generator_mul_basis_of_descent cs q b hred i w h

variable (hbraid : ∀ i j, word q (CoxeterSystem.braidWord M i j) =
  word q (CoxeterSystem.braidWord M j i))

omit hred

def parameterEvaluator : CoxeterHeckePresentationR2.Algebra R M q →ₐ[R] R :=
  evaluate R M q q (fun i => by simp) hbraid

@[simp] theorem parameterEvaluator_generator (i : ι) :
    parameterEvaluator q hbraid (generator R M q i) = q i := by
  simp [parameterEvaluator]

def weight (w : W) : R := parameterEvaluator q hbraid (b w)

include hred

theorem weight_reduced_word (ω : List ι) (hω : cs.IsReduced ω) :
    weight q b hbraid (cs.wordProd ω) = word q ω := by
  rw [weight, hred ω hω]
  simp [word, map_list_prod, List.map_map, Function.comp_def]

theorem weight_one : weight q b hbraid (1 : W) = 1 := by
  rw [weight, basis_one cs q b hred, map_one]

theorem weight_ascent (i : ι) (w : W)
    (h : cs.length (cs.simple i * w) = cs.length w + 1) :
    weight q b hbraid (cs.simple i * w) = q i * weight q b hbraid w := by
  unfold weight
  rw [← generator_mul_basis_of_ascent cs q b hred i w h, map_mul,
    parameterEvaluator_generator]

section Ordered
variable [LinearOrder R] [IsStrictOrderedRing R]

theorem weight_pos (hq : ∀ i, 0 < q i) (w : W) : 0 < weight q b hbraid w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [weight_reduced_word cs q b hred hbraid ω hω]
  apply List.prod_pos
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  exact hq i

end Ordered
end Feit.HeckeCoxeterBasisConsequencesR2
