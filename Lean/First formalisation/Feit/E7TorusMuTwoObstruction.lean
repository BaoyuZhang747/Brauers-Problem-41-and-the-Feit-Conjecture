import Feit.E7TorusFrobeniusCokernel

/-! Identify the verified point-map kernel and Frobenius fixed-point quotient
with the literal group of square-one units. These are actual field-valued
mu2 points; no group-scheme or algebraic E7 comparison is asserted. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice

variable (K : Type*) [Field K]

def muTwoUnits : Subgroup Kˣ where
  carrier := {u | u ^ 2 = 1}
  one_mem' := one_pow 2
  mul_mem' hu hv := by
    change (_ * _) ^ 2 = 1
    rw [mul_pow, hu, hv, one_mul]
  inv_mem' hu := by
    change _⁻¹ ^ 2 = 1
    rw [inv_pow, hu, inv_one]

def kernelMuTwoMap : (characterPointMap (A := Additive Kˣ)).ker →+
    Additive (muTwoUnits K) where
  toFun z := Additive.ofMul ⟨(z.1 (coordinateCharacter 0)).toMul, by
    change (z.1 (coordinateCharacter 0)).toMul ^ 2 = 1
    have h := congrArg Additive.toMul (point_kernel_parameter_twice z.1 z.2)
    simpa only [toMul_zsmul, zpow_ofNat, toMul_zero] using h⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    rfl
  map_add' s t := by
    apply Additive.toMul.injective
    apply Subtype.ext
    rfl

theorem kernelMuTwoMap_injective : Function.Injective (kernelMuTwoMap K) := by
  intro s t h
  have he : s.1 (coordinateCharacter 0) = t.1 (coordinateCharacter 0) := by
    apply Additive.toMul.injective
    exact congrArg (fun u : Additive (muTwoUnits K) => u.toMul.1) h
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  rw [point_kernel_formula s.1 s.2 x, point_kernel_formula t.1 t.2 x, he]

theorem kernelMuTwoMap_surjective : Function.Surjective (kernelMuTwoMap K) := by
  intro u
  have hu : (2 : ℤ) • Additive.ofMul u.toMul.1 = 0 := by
    apply Additive.toMul.injective
    simpa only [toMul_zsmul, toMul_ofMul, zpow_ofNat, toMul_zero] using
      (show u.toMul.1 ^ 2 = 1 from u.toMul.2)
  refine ⟨⟨halfEvaluationPoint (Additive.ofMul u.toMul.1),
    halfEvaluationPoint_in_kernel _ hu⟩, ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  exact congrArg Additive.toMul (halfEvaluationPoint_coordinate_zero _)

def kernelMuTwoEquiv : (characterPointMap (A := Additive Kˣ)).ker ≃+
    Additive (muTwoUnits K) :=
  AddEquiv.ofBijective (kernelMuTwoMap K)
    ⟨kernelMuTwoMap_injective K, kernelMuTwoMap_surjective K⟩

variable [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]

def frobeniusFixedQuotientMuTwoEquiv (n : ℕ) (hn : 0 < n) :
    characterFixedPoints (iterateFrobenius K p n) ECharacter ⧸
      (fixedCharacterPointMap (iterateFrobenius K p n)).range ≃+
        Additive (muTwoUnits K) :=
  (frobeniusFixedQuotientKernelEquiv K p n hn).trans (kernelMuTwoEquiv K)

end Feit.E7CoordinateLattice
