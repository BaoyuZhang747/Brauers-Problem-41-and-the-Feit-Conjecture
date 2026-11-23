import Feit.E7CyclicTwentyFourLineR36

/-! The prescribed line on the original three cyclic factors of the
diagonal E7 carrier.  In characteristic three its two order-three factors
are retained separately; no faithfulness or cyclicity of their product is used. -/

noncomputable section
namespace Feit.E7DiagonalProductLineR38
open CyclicCarrierValueField CyclicComplexPairingR3

variable {U V W : Type*} [Group U] [Group V] [Group W]

/-- Construct the same three prescribed values, their exact field, and the
literal order-24 element used when p is not three.  The order-eight element
used when p is three is the first factor generator itself. -/
theorem exists_line (u : U) (v : V) (w : W)
    (hu : ∀ x : U, x ∈ Subgroup.zpowers u)
    (hv : ∀ x : V, x ∈ Subgroup.zpowers v)
    (hw : ∀ x : W, x ∈ Subgroup.zpowers w)
    (p : ℕ) (hp : 0 < p)
    (hu8 : orderOf u = 8) (hv3 : orderOf v = 3) (hwp : orderOf w = p) :
    ∃ kappa : U × (V × W) →* ℂˣ,
      kappa (u, 1, 1) = complexRoot 8 ∧
      kappa (1, v, 1) = complexRoot 3 ∧
      kappa (1, 1, w) = complexRoot p ∧
      characterField (fun x => (kappa x : ℂ)) = cyclotomicField (Nat.lcm 24 p) ∧
      kappa (u ^ 3, v ^ 2, 1) = complexRoot 24 ∧
      orderOf (u ^ 3, v ^ 2, (1 : W)) = 24 := by
  let chi8 := cyclicLine u hu (complexRoot 8)
    (IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive 8 (by decide))) hu8
  let chi3 := cyclicLine v hv (complexRoot 3)
    (IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive 3 (by decide))) hv3
  let chip := cyclicLine w hw (complexRoot p)
    (IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive p (Nat.ne_of_gt hp))) hwp
  have h8 : chi8 u = complexRoot 8 := cyclicLine_generator _ _ _ _ _
  have h3 : chi3 v = complexRoot 3 := cyclicLine_generator _ _ _ _ _
  have hP : chip w = complexRoot p := cyclicLine_generator _ _ _ _ _
  have hf8 : characterField (fun x => (chi8 x : ℂ)) = cyclotomicField 8 :=
    cyclicLine_field u hu (by decide) _ _ hu8
  have hf3 : characterField (fun x => (chi3 x : ℂ)) = cyclotomicField 3 :=
    cyclicLine_field v hv (by decide) _ _ hv3
  have hfp : characterField (fun x => (chip x : ℂ)) = cyclotomicField p :=
    cyclicLine_field w hw hp _ _ hwp
  let kappa := chi8.coprod (chi3.coprod chip)
  refine ⟨kappa, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [kappa, h8]
  · simp [kappa, h3]
  · simp [kappa, hP]
  · change characterField (fun x => (chi8.coprod (chi3.coprod chip) x : ℂ)) = _
    rw [coprod_field, coprod_field, hf8, hf3, hfp, ← sup_assoc,
      cyclotomicField_sup (by decide : 0 < 8) (by decide : 0 < 3)]
    change cyclotomicField 24 ⊔ cyclotomicField p = _
    exact cyclotomicField_sup (by decide) hp
  · change chi8 (u ^ 3) * (chi3 (v ^ 2) * chip 1) = _
    rw [map_pow, map_pow, map_one, mul_one, h8, h3]
    have hr8 : complexRoot 24 ^ 3 = complexRoot 8 := by
      apply Units.ext
      exact congrArg (fun z : cyclotomicClosure => (z : ℂ))
        (CanonicalCyclicExtension.primitiveRoot_mul_pow_left 3 8)
    have hr3 : complexRoot 24 ^ 8 = complexRoot 3 := by
      apply Units.ext
      exact congrArg (fun z : cyclotomicClosure => (z : ℂ))
        (CanonicalCyclicExtension.primitiveRoot_mul_pow_right 3 8)
    rw [← hr8, ← hr3, ← pow_mul, ← pow_mul, ← pow_add]
    change complexRoot 24 ^ 25 = complexRoot 24
    rw [show 25 = 24 + 1 from rfl, pow_add,
      (complexRoot_primitive 24 (by decide)).pow_eq_one, one_mul, pow_one]
  · rw [Prod.orderOf, Prod.orderOf]
    simp only [Prod.fst, Prod.snd, orderOf_one, Nat.lcm_one_right]
    rw [orderOf_pow' u (by decide : 3 ≠ 0),
      orderOf_pow' v (by decide : 2 ≠ 0), hu8, hv3]
    decide

end Feit.E7DiagonalProductLineR38
