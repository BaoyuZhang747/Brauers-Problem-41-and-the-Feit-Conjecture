import Feit.ConductorWidthQuadraticProjectorGaloisC
import Feit.ConductorWidthWeilRational
import Feit.ConductorWidthUnitaryGauss

/-! The actual quadratic projector trace on the graph coset lies in
Q times sqrt(-q), with the field conclusion derived from its proved
Galois covariance and finite-character cyclotomic membership. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary
variable (q : ℕ) [Fact q.Prime]
local instance quadraticProjectorFieldFintypeNormOne : Fintype (normOne q) := Fintype.ofFinite _

theorem centralQuadratic_mem_closure (hq : Admissible q) (z : normOne q) :
    (centralQuadratic q hq z : ℂ) ∈ cyclotomicClosure := by
  rw [centralQuadratic_apply]
  split_ifs
  · exact cyclotomicClosure.one_mem
  · exact cyclotomicClosure.neg_mem cyclotomicClosure.one_mem

theorem quadraticProjectorTrace_mem_closure (hq : Admissible q) (g : Symp q) :
    quadraticProjectorTrace q hq g ∈ cyclotomicClosure := by
  unfold quadraticProjectorTrace linearWeightedAverage
  apply cyclotomicClosure.mul_mem
  · exact cyclotomicClosure.inv_mem (cyclotomicClosure.natCast_mem _)
  · apply cyclotomicClosure.sum_mem
    intro z _
    exact cyclotomicClosure.mul_mem (centralQuadratic_mem_closure q hq z⁻¹)
      (representation_character_mem_closure (sympWeilRepresentation q hq) _)

theorem quadraticProjectorTrace_outer_field (hq : Admissible q) (s : SU3 q) :
    ∃ r : ℚ,
      quadraticProjectorTrace q hq (outerSymp q * unitarySymp q (specialInclusion q s)) =
        (r : ℂ) * (Complex.I * (Real.sqrt (q : ℝ) : ℂ)) := by
  apply outer_value_of_quadratic_covariance q hq _ (quadraticProjectorTrace_mem_closure q hq _)
  intro τ
  obtain ⟨a, ha⟩ := primeCharacter_galois q τ
  exact ⟨a, ha, quadraticProjectorTrace_outer_galois q hq τ a ha s⟩

end Feit.ConductorWidthWeil

