import Feit.TypeA4PairCoefficientCentralizerR23
import Feit.SimpleProductInner

/-! The SAME corrected matrix cyclic subgroup acts faithfully modulo inner
automorphisms. Innerness constructs an actual centralizing ambient element,
so the already-proved centralizer theorem forces the cyclic coordinate to
be one. No triviality of the remaining center or original Carter comparison
is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairCorrectedOuterActionR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedFrobeniusR21 CyclicAutomorphismAmbient

attribute [local instance] rootFintype

variable (k : Type*) [Field k] [Finite k]
variable (p : ℕ) [ExpChar k p] [PerfectRing k p]
variable {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5) (hp : orderOf (p : ZMod 5) = 4)
variable (n : ℕ)

include hζ hp in
theorem cyclic_mem_inner_iff_one
    (a : Subgroup.zpowers (correctedRootFrobenius k p n)) :
    a.val ∈ innerAutomorphisms (rootGenerated k) ↔ a = 1 := by
  constructor
  · rintro ⟨g, hg⟩
    let c : Ambient (correctedRootFrobenius k p n) := ⟨g⁻¹, a⟩
    have hc : c ∈ Subgroup.centralizer
        (normal (correctedRootFrobenius k p n) : Set _) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro x hx
      have hr : x.right = 1 := hx
      apply SemidirectProduct.ext
      · change x.left * (Subgroup.zpowers (correctedRootFrobenius k p n)).subtype
            x.right g⁻¹ = g⁻¹ * a.val x.left
        rw [hr]
        simp only [map_one, MulAut.one_apply]
        rw [← hg, MulAut.conj_apply]
        simp only [mul_assoc, inv_mul_cancel_left]
      · change x.right * a = a * x.right
        rw [hr, one_mul, mul_one]
    exact TypeA4PairCoefficientCentralizerR23.centralizer_right_eq_one
      k p hζ hp n c hc
  · intro ha
    subst a
    exact ⟨1, map_one (MulAut.conj : rootGenerated k →* MulAut (rootGenerated k))⟩

include hζ hp in
theorem pow_mem_inner_iff_one (m : ℕ) :
    correctedRootFrobenius k p n ^ m ∈ innerAutomorphisms (rootGenerated k) ↔
      correctedRootFrobenius k p n ^ m = 1 := by
  have h := cyclic_mem_inner_iff_one k p hζ hp n
    ⟨correctedRootFrobenius k p n ^ m,
      Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩
  exact h.trans ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩

/-- The literal restriction of the existing outer-automorphism quotient. -/
def outerHom : Subgroup.zpowers (correctedRootFrobenius k p n) →*
    MulAut (rootGenerated k) ⧸ innerAutomorphisms (rootGenerated k) :=
  (outerAutomorphismMap (rootGenerated k)).comp
    (Subgroup.zpowers (correctedRootFrobenius k p n)).subtype

include hζ hp in
theorem outerHom_injective : Function.Injective (outerHom k p n) := by
  apply (injective_iff_map_eq_one (outerHom k p n)).mpr
  intro a ha
  apply (cyclic_mem_inner_iff_one k p hζ hp n a).mp
  exact (QuotientGroup.eq_one_iff a.val).mp ha

end Feit.TypeA4PairCorrectedOuterActionR23
