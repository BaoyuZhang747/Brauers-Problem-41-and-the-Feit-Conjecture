import Feit.E7DiagonalLangPhaseR43
import Feit.LangCarrierGeometryR11

/-! Use the same actual Lang witness in the original fixed-point semidirect
product. The lower subgroup, phase character, corrected generator, quotient
coset, period and power are constructed from the retained Lang geometry.
Actual E7 embeddings into S and the diagonal-torus action remain explicit. -/

noncomputable section
open scoped IsMulCommutative
namespace Feit.E7DiagonalSameLangR43
open LangCarrierGeometryR11 EndomorphismFixedPeriodR11

variable {X : Type} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r)
    [Finite (fixed sigma r)] (L0 : Subgroup X) [IsMulCommutative L0]
    (hL0 : ∀ l : L0, sigma l.val = l.val) (c0 : L0) (m j : ℕ) (b : X)
    (hLang : b⁻¹ * sigma^[r] b = ((c0 ^ (m * j) : L0).val)⁻¹)

local notation "I" => Ambient sigma r hr
local notation "D" => normal sigma r hr
local notation "L" => lower sigma r hr L0 hL0 (c0 ^ (m * j)) b hLang
local notation "h" => element sigma r hr L0 hL0 (c0 ^ (m * j)) b hLang
local notation "phi" => SemidirectProduct.inr
  (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))

theorem exists_raw_from_same_lang (S T : Subgroup I) [IsMulCommutative T]
    (hSD : S ≤ D) (hLS : L ≤ S) (hTD : T ≤ D) (hST : S ⊔ T = D)
    (hnonabelian : ¬ IsMulCommutative S)
    (hcommute : ∀ l : L, ∀ t : T, Commute (l : I) (t : I)) (hd : Disjoint L T)
    (kappa0 : L0 →* ℂˣ) (K : IntermediateField ℚ ℂ)
    (hkappa0 : characterField (fun l => (kappa0 l : ℂ)) = K)
    (field : MulAut T) (hfield : ∀ t : T, (field t : I) = h * (t : I) * h⁻¹)
    (horder : orderOf (automorphism sigma r hr) = r)
    (a B : ℕ) [NeZero B] (hrange : r = 2 ^ a * m)
    (hc0 : kappa0 c0 = CyclicComplexPairingR3.complexRoot B) :
    Nonempty (E7DiagonalSamePairR43.RawCarrier S D phi K
      (CyclicNormReturnExponent.rootUnit a
        (CanonicalCyclicExtension.primitiveRoot_isPrimitive (B * 2 ^ a)) ^ j)) := by
  let e := lowerEquiv sigma r hr L0 hL0 (c0 ^ (m * j)) b hLang
  letI : IsMulCommutative L := IsMulCommutative.of_comm (by
    intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, mul_comm x y])
  let kappa : L →* ℂˣ := kappa0.comp e.symm.toMonoidHom
  have hkappa : characterField (fun l => (kappa l : ℂ)) = K :=
    (characterField_comp_eq_of_surjective (fun l => (kappa0 l : ℂ))
      e.symm e.symm.surjective).trans hkappa0
  have hc : kappa (e c0) = CyclicComplexPairingR3.complexRoot B := by
    simpa only [kappa, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using hc0
  have hfix : ∀ l : L, h * (l : I) * h⁻¹ = l := by
    intro l
    obtain ⟨l, rfl⟩ := e.surjective l
    exact mul_inv_eq_iff_eq_mul.mpr
      (element_commutes sigma r hr L0 hL0 (c0 ^ (m * j)) b hLang l).eq
  have hcoset : QuotientGroup.mk' D h = QuotientGroup.mk' D phi :=
    (CyclicAutomorphismAmbient.quotientEquiv (automorphism sigma r hr)).injective rfl
  have hperiod : CyclicNormCarrier.period D h = 2 ^ a * m :=
    (element_period sigma r hr L0 hL0 (c0 ^ (m * j)) b hLang horder).trans hrange
  have hpower : h ^ (2 ^ a * m) = (e c0 : I) ^ (m * j) := by
    rw [← hrange, element_power]
    exact congrArg (fun l : L => (l : I)) (map_pow e c0 (m * j))
  exact E7DiagonalLangPhaseR43.exists_raw_from_lang S D L T hSD hLS hTD hST
    hnonabelian hcommute hd kappa K hkappa phi h
    (CyclicAutomorphismAmbient.generator_spans (automorphism sigma r hr)) hcoset
    hfix field hfield a B m j hperiod (e c0) hpower hc

end Feit.E7DiagonalSameLangR43
