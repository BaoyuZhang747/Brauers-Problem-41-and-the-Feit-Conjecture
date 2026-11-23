import Feit.FiniteGreenCoefficientExtensionR3
import Feit.CharacterField

/-! Fields of actual normalized characteristic-map coordinates.

The weighted symmetric polynomial is descended coefficientwise to any
genuine intermediate field of complex numbers. The already constructed
rational Hall--Littlewood basis descends to the same field, so its coordinate
field equals the monomial coefficient field exactly. Only the original
general integral Hall--Littlewood inputs are explicit; no character or
packet comparison is asserted or assumed.
-/

noncomputable section
open scoped BigOperators
namespace Feit.GreenCoordinateFieldR4
open MultialphabetSymmetricCoordinatesR3 MultialphabetSymmetricBaseChangeR3
  FiniteGreenCoefficientExtensionR3 FinitePrimaryBasisIndicesR3

variable {O : Type*} [Fintype O] [DecidableEq O]

/-- Literal monomial coefficient field, without a character interpretation. -/
def polynomialField {n : ℕ} (p : MvPolynomial (O × Fin n) ℂ) :
    IntermediateField ℚ ℂ := characterField (fun d => p.coeff d)

/-- Actual descent to an intermediate field; no polynomial-lift premise. -/
theorem exists_field_lift (K : IntermediateField ℚ ℂ) (w : O → ℕ) (n N : ℕ)
    (hw : ∀ o, 0 < w o) (p : space ℂ w n N)
    (hp : ∀ d, p.val.coeff d ∈ K) :
    ∃ q : space K w n N, mapCoefficients (algebraMap K ℂ) q = p := by
  let c : OrbitCoordinates K w n N := fun k a =>
    ⟨coordinateEquiv ℂ w n N hw p k a, hp _⟩
  let q : space K w n N := (coordinateEquiv K w n N hw).symm c
  refine ⟨q, (coordinateEquiv ℂ w n N hw).injective ?_⟩
  rw [coordinateEquiv_map]
  change (fun k a => algebraMap K ℂ (coordinateEquiv K w n N hw
    ((coordinateEquiv K w n N hw).symm c) k a)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem coefficients_mem_of_lift (K : IntermediateField ℚ ℂ)
    {w : O → ℕ} {n N : ℕ} (q : space K w n N) :
    ∀ d, (mapCoefficients (algebraMap K ℂ) q).val.coeff d ∈ K := by
  intro d
  rw [mapCoefficients_val, MvPolynomial.coeff_map]
  exact (q.val.coeff d).property

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (w : O → ℕ) (n : ℕ) (hw : ∀ o, 0 < w o) (Q : ℚ) (hQ : Q ≠ 0)

/-- The actual normalized coordinates lie in precisely the same intermediate
fields as the actual polynomial coefficients. -/
theorem coordinates_mem_iff (K : IntermediateField ℚ ℂ) (p : space ℂ w n n) :
    (∀ i, (characteristicBasis h hb w n hw Q hQ ℂ).repr p i ∈ K) ↔
      ∀ d, p.val.coeff d ∈ K := by
  classical
  constructor
  · intro hp
    let c : Index w n → K := fun i =>
      ⟨(characteristicBasis h hb w n hw Q hQ ℂ).repr p i, hp i⟩
    let q : space K w n n := ∑ i, c i • characteristicBasis h hb w n hw Q hQ K i
    have he : mapCoefficients K.val.toRingHom q = p := by
      change mapCoefficients K.val.toRingHom
        (∑ i, c i • characteristicBasis h hb w n hw Q hQ K i) = p
      simp only [mapCoefficients_sum, mapCoefficients_smul]
      calc
        _ = ∑ i, (characteristicBasis h hb w n hw Q hQ ℂ).repr p i •
            characteristicBasis h hb w n hw Q hQ ℂ i := by
          apply Finset.sum_congr rfl
          intro i _
          have hi : mapCoefficients K.val.toRingHom
              (characteristicBasis h hb w n hw Q hQ K i) =
              characteristicBasis h hb w n hw Q hQ ℂ i :=
            map_characteristicBasis h hb w n hw Q hQ K K.val i
          rw [hi]
          rfl
        _ = p := (characteristicBasis h hb w n hw Q hQ ℂ).sum_repr p
    have hem : mapCoefficients (algebraMap K ℂ) q = p := he
    rw [← hem]
    exact coefficients_mem_of_lift K q
  · intro hp
    obtain ⟨q, hq⟩ := exists_field_lift K w n n hw p hp
    intro i
    have he := coefficients_algebraMap h hb w n hw Q hQ K K.val q i
    have hem : mapCoefficients K.val.toRingHom q = p := hq
    rw [hem] at he
    rw [he]
    exact ((characteristicBasis h hb w n hw Q hQ K).repr q i).property

theorem coordinateField_eq (p : space ℂ w n n) :
    characterField (fun i => (characteristicBasis h hb w n hw Q hQ ℂ).repr p i) =
      polynomialField p.val := by
  apply le_antisymm
  · apply characterField_le_iff.mpr
    apply (coordinates_mem_iff h hb w n hw Q hQ (polynomialField p.val) p).mpr
    exact fun d => mem_characterField _ d
  · apply characterField_le_iff.mpr
    apply (coordinates_mem_iff h hb w n hw Q hQ
      (characterField (fun i => (characteristicBasis h hb w n hw Q hQ ℂ).repr p i)) p).mp
    exact fun i => mem_characterField _ i

/-- Evaluating the genuine coordinates at any actual index map cannot
enlarge the polynomial field. No character comparison is built into this. -/
theorem indexedValue_field_le {X : Type*} (p : space ℂ w n n) (index : X → Index w n) :
    characterField (fun x => (characteristicBasis h hb w n hw Q hQ ℂ).repr p (index x)) ≤
      polynomialField p.val := by
  rw [← coordinateField_eq h hb w n hw Q hQ p]
  exact characterField_comp_le _ index

end Feit.GreenCoordinateFieldR4
