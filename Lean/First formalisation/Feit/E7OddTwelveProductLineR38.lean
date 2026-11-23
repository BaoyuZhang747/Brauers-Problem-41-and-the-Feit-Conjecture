import Feit.CyclicCarrierValueField
import Feit.CyclicComplexPairingR3

/-! The literal C4 x C3 x Cp line in lit:e7-odd-subgroup.
The two order-three factors at p=3 remain independent. The same root/actor
embedding is an original application, not a premise about a desired carrier. -/

noncomputable section
namespace Feit.E7OddTwelveProductLineR38
open CyclicCarrierValueField CyclicComplexPairingR3

variable {U V W : Type*} [Group U] [Group V] [Group W]

/-- The prescribed values i, zeta3 and zetap give the exact smaller field. -/
theorem exists_line (u : U) (v : V) (w : W)
    (hu : ∀ x : U, x ∈ Subgroup.zpowers u)
    (hv : ∀ x : V, x ∈ Subgroup.zpowers v)
    (hw : ∀ x : W, x ∈ Subgroup.zpowers w)
    (p : ℕ) (hp : 0 < p)
    (hu4 : orderOf u = 4) (hv3 : orderOf v = 3) (hwp : orderOf w = p) :
    ∃ kappa : U × (V × W) →* ℂˣ,
      (kappa (u, 1, 1) : ℂ) = Complex.I ∧
      kappa (1, v, 1) = complexRoot 3 ∧
      kappa (1, 1, w) = complexRoot p ∧
      characterField (fun x => (kappa x : ℂ)) = cyclotomicField (Nat.lcm 12 p) := by
  let iunit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hi : IsPrimitiveRoot (iunit : ℂ) 4 := Complex.isPrimitiveRoot_I
  let chi4 := cyclicLine u hu iunit hi hu4
  let chi3 := cyclicLine v hv (complexRoot 3)
    (IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive 3 (by decide))) hv3
  let chip := cyclicLine w hw (complexRoot p)
    (IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive p (Nat.ne_of_gt hp))) hwp
  have h4 : chi4 u = iunit := cyclicLine_generator _ _ _ _ _
  have h3 : chi3 v = complexRoot 3 := cyclicLine_generator _ _ _ _ _
  have hP : chip w = complexRoot p := cyclicLine_generator _ _ _ _ _
  have hf4 : characterField (fun x => (chi4 x : ℂ)) = cyclotomicField 4 :=
    cyclicLine_field u hu (by decide) _ _ hu4
  have hf3 : characterField (fun x => (chi3 x : ℂ)) = cyclotomicField 3 :=
    cyclicLine_field v hv (by decide) _ _ hv3
  have hfp : characterField (fun x => (chip x : ℂ)) = cyclotomicField p :=
    cyclicLine_field w hw hp _ _ hwp
  let kappa := chi4.coprod (chi3.coprod chip)
  refine ⟨kappa, ?_, ?_, ?_, ?_⟩
  · simp [kappa, h4, iunit]
  · simp [kappa, h3]
  · simp [kappa, hP]
  · change characterField (fun x => (chi4.coprod (chi3.coprod chip) x : ℂ)) = _
    rw [coprod_field, coprod_field, hf4, hf3, hfp, ← sup_assoc,
      cyclotomicField_sup (by decide : 0 < 4) (by decide : 0 < 3)]
    change cyclotomicField 12 ⊔ cyclotomicField p = _
    exact cyclotomicField_sup (by decide) hp

/-- The six values use the same u and v and leave the p-coordinate equal to one. -/
theorem six_values (u : U) (v : V) (kappa : U × (V × W) →* ℂˣ)
    (hu : (kappa (u, 1, 1) : ℂ) = Complex.I)
    (hv : kappa (1, v, 1) = complexRoot 3) :
    (kappa 1 : ℂ) = 1 ∧
    (kappa (u ^ 2, 1, 1) : ℂ) = -1 ∧
    kappa (1, v, 1) = complexRoot 3 ∧
    (kappa (1, v ^ 2, 1) : ℂ) = (complexRoot 3 : ℂ) ^ 2 ∧
    (kappa (u, 1, 1) : ℂ) = Complex.I ∧
    (kappa (u⁻¹, 1, 1) : ℂ) = -Complex.I := by
  have hu2 : kappa (u ^ 2, 1, 1) = kappa (u, 1, 1) ^ 2 := by
    simpa only [Prod.pow_mk, one_pow] using kappa.map_pow (u, 1, 1) 2
  have hv2 : kappa (1, v ^ 2, 1) = kappa (1, v, 1) ^ 2 := by
    simpa only [Prod.pow_mk, one_pow] using kappa.map_pow (1, v, 1) 2
  have hui : kappa (u⁻¹, 1, 1) = (kappa (u, 1, 1))⁻¹ := by
    simpa only [Prod.inv_mk, inv_one] using kappa.map_inv (u, 1, 1)
  refine ⟨by simp, ?_, hv, ?_, hu, ?_⟩
  · rw [hu2, Units.val_pow_eq_pow_val, hu, Complex.I_sq]
  · rw [hv2, Units.val_pow_eq_pow_val, hv]
  · rw [hui, Units.val_inv_eq_inv_val, hu, Complex.inv_I]

/-- Every displayed xi is attained by its literal table element in this same product. -/
theorem exists_six_target (u : U) (v : V) (kappa : U × (V × W) →* ℂˣ)
    (hu : (kappa (u, 1, 1) : ℂ) = Complex.I)
    (hv : kappa (1, v, 1) = complexRoot 3) (xi : ℂ)
    (hxi : xi = 1 ∨ xi = -1 ∨ xi = (complexRoot 3 : ℂ) ∨
      xi = (complexRoot 3 : ℂ) ^ 2 ∨ xi = Complex.I ∨ xi = -Complex.I) :
    ∃ n : U × (V × W),
      (n = 1 ∨ n = (u ^ 2, 1, 1) ∨ n = (1, v, 1) ∨
        n = (1, v ^ 2, 1) ∨ n = (u, 1, 1) ∨ n = (u⁻¹, 1, 1)) ∧
      (kappa n : ℂ) = xi := by
  obtain ⟨h1, hm1, h3, h32, hI, hmI⟩ := six_values u v kappa hu hv
  rcases hxi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, h1⟩
  · exact ⟨(u ^ 2, 1, 1), Or.inr (Or.inl rfl), hm1⟩
  · exact ⟨(1, v, 1), Or.inr (Or.inr (Or.inl rfl)), congrArg Units.val h3⟩
  · exact ⟨(1, v ^ 2, 1), Or.inr (Or.inr (Or.inr (Or.inl rfl))), h32⟩
  · exact ⟨(u, 1, 1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hI⟩
  · exact ⟨(u⁻¹, 1, 1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hmI⟩

end Feit.E7OddTwelveProductLineR38
