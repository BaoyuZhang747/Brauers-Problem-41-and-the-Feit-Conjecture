import Feit.ConductorWidthUnitaryOuter
import Feit.ConductorWidthUnitaryDistinct
import Feit.ConductorWidthUnitarySimple
import Feit.ConductorWidthPrimitiveTransport

/-! All structural local hypotheses for the actual unitary code factors.
The only remaining character data are their actual local irreducible
characters and trace/degree identities; simplicity and primitivity are
proved here from the original matrix groups and degree. -/

noncomputable section
namespace Feit.ConductorWidthUnitary
open ConductorWidthUnitaryHeisenberg
variable (q : ℕ) [Fact q.Prime]

instance outerFinite : Finite (Outer q) :=
  Finite.of_equiv (SU3 q × Multiplicative (ZMod 2)) SemidirectProduct.equivProd.symm

theorem base_simple (hq : Admissible q) : IsSimpleGroup ((parity q).ker) := by
  letI := specialUnitary_simple q hq
  exact (baseEquiv q).symm.isSimpleGroup

theorem base_nonabelian (hq : Admissible q) :
    ∃ x y : (parity q).ker, x * y ≠ y * x := by
  obtain ⟨x, y, hxy⟩ := nonabelian q hq
  refine ⟨baseEquiv q x, baseEquiv q y, ?_⟩
  intro he
  apply hxy
  apply (baseEquiv q).injective
  simpa only [map_mul] using he

theorem base_card (hq : Admissible q) :
    Nat.card ((parity q).ker) = q ^ 3 * (q ^ 3 + 1) * (q ^ 2 - 1) := by
  rw [← Nat.card_congr (baseEquiv q).toEquiv]
  exact original_SU3_card q hq

theorem prime_dvd_base_card (hq : Admissible q) : q ∣ Nat.card ((parity q).ker) := by
  rw [base_card q hq]
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_pow_self q (by decide : 3 ≠ 0)) _) _

theorem base_character_primitive (hq : Admissible q)
    (χ : OrdinaryIrreducibleCharacter ((parity q).ker))
    (hd : χ.degree = q * (q - 1)) : χ.IsPrimitive := by
  apply (χ.isPrimitive_pullbackOfEquiv_iff (baseEquiv q)).mp
  exact primitive_of_degree q hq (χ.pullbackOfEquiv (baseEquiv q)) hd

theorem base_character_nontrivial (hq : Admissible q)
    (χ : OrdinaryIrreducibleCharacter ((parity q).ker))
    (hd : χ.degree = q * (q - 1)) : χ.character ≠ fun _ => 1 := by
  intro he
  have h := congrFun he 1
  rw [χ.character_one] at h
  have hdegree : χ.degree = 1 := by exact_mod_cast h
  have hq3 := admissible_ge_three hq
  have hsub := Nat.sub_add_cancel (show 1 ≤ q by omega)
  nlinarith

theorem base_pairwise_nonisomorphic {I : Type*} (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (hp : ∀ i, Admissible (p i)) (hinj : Function.Injective p) :
    Pairwise (fun i j => ¬ Nonempty ((parity (p i)).ker ≃* (parity (p j)).ker)) := by
  intro i j hij h
  obtain ⟨e⟩ := h
  exact pairwise_nonisomorphic p hp hinj hij
    ⟨((baseEquiv (p i)).trans e).trans (baseEquiv (p j)).symm⟩

end Feit.ConductorWidthUnitary
