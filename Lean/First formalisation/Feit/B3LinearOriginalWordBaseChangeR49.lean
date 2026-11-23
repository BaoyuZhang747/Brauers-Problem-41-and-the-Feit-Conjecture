import Feit.B3LinearOriginalAverageBaseChangeR49
import Feit.B3LinearOriginalProjectorR46

/-! Algebraic continuation of the literal original averaging base change.
The existing tensor/conjugation maps form a ring homomorphism. Thus the same
six-word coefficient formulas, corrected inverse word and signed primitive
projector formula are preserved. In original applications the three generator
equalities are outputs of original_average_conjugation, not new source inputs.
No full commutant decomposition or character/field outcome is asserted here. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct BigOperators
namespace Feit.B3LinearOriginalWordBaseChangeR49
open B3LinearOriginalProjectorR46 B3LinearCrossedOperatorsR46 B3LinearSignProjectorsR46

variable {K V W : Type*} [Field K] [CharZero K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
  (E : ℂ ⊗[K] V ≃ₗ[ℂ] W)

def operatorMap : Module.End K V →+* Module.End ℂ W :=
  E.conjRingEquiv.toRingHom.comp (Module.End.baseChangeHom K ℂ V).toRingHom

theorem operatorMap_apply (T : Module.End K V) :
    operatorMap E T = E.conj (T.baseChange ℂ) := rfl

theorem operatorMap_smul (c : K) (T : Module.End K V) :
    operatorMap E (c • T) = algebraMap K ℂ c • operatorMap E T := by
  change E.conjAlgEquiv ℂ ((c • T).baseChange ℂ) =
    algebraMap K ℂ c • E.conjAlgEquiv ℂ (T.baseChange ℂ)
  rw [LinearMap.baseChange_smul,
    ← IsScalarTower.algebraMap_smul ℂ c (T.baseChange ℂ)]
  exact map_smul (E.conjAlgEquiv ℂ) (algebraMap K ℂ c) (T.baseChange ℂ)

theorem original_word_map (a b : Module.End K V) (k : Fin 6) :
    operatorMap E (word a b k) = word (operatorMap E a) (operatorMap E b) k := by
  fin_cases k <;> simp [word, map_mul]

theorem original_word_sum_map (a b : Module.End K V) (coeff : Fin 6 → K) :
    operatorMap E (∑ k, coeff k • word a b k) =
      ∑ k, algebraMap K ℂ (coeff k) • word (operatorMap E a) (operatorMap E b) k := by
  simp only [map_sum, operatorMap_smul, original_word_map]

theorem original_polynomial_conjugation
    (a b p : Module.End K V) (aC bC pC : Module.End ℂ W)
    (coeff : Fin 6 → K)
    (ha : operatorMap E a = aC) (hb : operatorMap E b = bC)
    (hp : p = ∑ k, coeff k • word a b k)
    (hpC : pC = ∑ k, algebraMap K ℂ (coeff k) • word aC bC k) :
    E.conj (p.baseChange ℂ) = pC := by
  change operatorMap E p = pC
  rw [hp, original_word_sum_map, ha, hb, hpC]

theorem original_corrected_map
    (a b j : (Module.End K V)ˣ) (aC bC jC : (Module.End ℂ W)ˣ)
    (ha : operatorMap E a.val = aC.val)
    (hb : operatorMap E b.val = bC.val)
    (hj : operatorMap E j.val = jC.val) :
    operatorMap E (corrected a b j).val = (corrected aC bC jC).val := by
  let F := Units.map (operatorMap E).toMonoidHom
  have haU : F a = aC := Units.ext ha
  have hbU : F b = bC := Units.ext hb
  have hjU : F j = jC := Units.ext hj
  have h : F (corrected a b j) = corrected aC bC jC := by
    simp only [corrected, longest, map_mul, map_inv, haU, hbU, hjU]
  exact congrArg (fun u : (Module.End ℂ W)ˣ => u.val) h

/-- Apply e to the literal matrix-unit word polynomial on the selected block;
the normalized corrected operator is constructed from the SAME three units. -/
theorem original_signed_projector_conjugation
    (a b j : (Module.End K V)ˣ) (aC bC jC : (Module.End ℂ W)ˣ)
    (e : Module.End K V) (eC : Module.End ℂ W)
    (ha : operatorMap E a.val = aC.val)
    (hb : operatorMap E b.val = bC.val)
    (hj : operatorMap E j.val = jC.val)
    (he : operatorMap E e = eC) (t : K) (ht : t ≠ 0)
    (htC : algebraMap K ℂ t ≠ 0) :
    E.conj ((projector (K := K) e (normalized (corrected a b j) t ht)).baseChange ℂ) =
      projector (K := ℂ) eC
        (normalized (corrected aC bC jC) (algebraMap K ℂ t) htC) := by
  change operatorMap E ((2 : K)⁻¹ • (e + e * (t⁻¹ • (corrected a b j).val))) =
    (2 : ℂ)⁻¹ • (eC + eC * ((algebraMap K ℂ t)⁻¹ • (corrected aC bC jC).val))
  rw [operatorMap_smul, map_add, map_mul, operatorMap_smul,
    original_corrected_map E a b j aC bC jC ha hb hj, he]
  simp only [map_inv₀, map_ofNat]

set_option pp.maxSteps 20000 in
#check original_polynomial_conjugation
set_option pp.maxSteps 20000 in
#check original_signed_projector_conjugation
end Feit.B3LinearOriginalWordBaseChangeR49
