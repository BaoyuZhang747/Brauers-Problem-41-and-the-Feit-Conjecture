import Feit.CyclicLineCoordinates
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Data.ZMod.Units

/-! Literal Chinese-remainder coordinates for actual cyclic quotient lines,
with coefficient actions given by the corresponding reductions of the same
primitive-root exponent. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclicLineCRTCoordinates

/-- A unit acts on the additive cyclic group by multiplication. -/
def unitAction (m : ℕ) : (ZMod m)ˣ →* MulAut (Multiplicative (ZMod m)) where
  toFun u :=
    { toFun := fun x => Multiplicative.ofAdd ((u : ZMod m) * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd ((↑u⁻¹ : ZMod m) * x.toAdd)
      left_inv := by intro x; simp [← mul_assoc]
      right_inv := by intro x; simp [← mul_assoc]
      map_mul' := by intro x y; exact congrArg Multiplicative.ofAdd (mul_add _ _ _) }
  map_one' := by ext x; simp
  map_mul' u v := by ext x; simp [mul_assoc]

@[simp] theorem unitAction_apply (m : ℕ) (u : (ZMod m)ˣ)
    (x : Multiplicative (ZMod m)) :
    (unitAction m u x).toAdd = (u : ZMod m) * x.toAdd := rfl

variable {E : Type*} [CommGroup E] [Finite E] [IsCyclic E]

def component {m : ℕ} (hm : m ∣ Nat.card E) :
    (E →* ℂˣ) →* Multiplicative (ZMod m) :=
  (ZMod.castHom hm (ZMod m)).toAddMonoidHom.toMultiplicative.comp
    CyclicLineCoordinates.coordinates.toMonoidHom

@[simp] theorem component_toAdd {m : ℕ} (hm : m ∣ Nat.card E) (ℓ : E →* ℂˣ) :
    (component hm ℓ).toAdd = (ZMod.castHom hm (ZMod m))
      (CyclicLineCoordinates.coordinates ℓ).toAdd := rfl

theorem component_coefficient {m : ℕ} (hm : m ∣ Nat.card E)
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ (Nat.card E))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ℓ : E →* ℂˣ) :
    component hm (LinearCharacterGalois.coefficient σ ℓ) =
      unitAction m (ZMod.unitsMap hm (hζ.autToPow ℚ σ)) (component hm ℓ) := by
  apply Multiplicative.toAdd.injective
  rw [component_toAdd, CyclicLineCoordinates.coordinates_coefficient hζ, map_mul]
  rfl

def coordinates {m n : ℕ} (hcard : Nat.card E = m * n) (hc : m.Coprime n) :
    (E →* ℂˣ) ≃* Multiplicative (ZMod m) × Multiplicative (ZMod n) :=
  CyclicLineCoordinates.coordinates.trans
    (((ZMod.ringEquivCongr hcard).toAddEquiv.toMultiplicative).trans
      (((ZMod.chineseRemainder hc).toAddEquiv.toMultiplicative).trans
        (MulEquiv.prodMultiplicative (ZMod m) (ZMod n))))

theorem coordinates_fst {m n : ℕ} (hcard : Nat.card E = m * n)
    (hc : m.Coprime n) (ℓ : E →* ℂˣ) :
    (coordinates hcard hc ℓ).1 = component (hcard ▸ dvd_mul_right m n) ℓ := by
  apply Multiplicative.toAdd.injective
  change ((RingHom.fst (ZMod m) (ZMod n)).comp
    ((ZMod.chineseRemainder hc).toRingHom.comp (ZMod.ringEquivCongr hcard).toRingHom))
      (CyclicLineCoordinates.coordinates ℓ).toAdd =
        (ZMod.castHom (hcard ▸ dvd_mul_right m n) (ZMod m))
          (CyclicLineCoordinates.coordinates ℓ).toAdd
  exact RingHom.congr_fun (Subsingleton.elim _ _) _

theorem coordinates_snd {m n : ℕ} (hcard : Nat.card E = m * n)
    (hc : m.Coprime n) (ℓ : E →* ℂˣ) :
    (coordinates hcard hc ℓ).2 = component (hcard ▸ dvd_mul_left n m) ℓ := by
  apply Multiplicative.toAdd.injective
  change ((RingHom.snd (ZMod m) (ZMod n)).comp
    ((ZMod.chineseRemainder hc).toRingHom.comp (ZMod.ringEquivCongr hcard).toRingHom))
      (CyclicLineCoordinates.coordinates ℓ).toAdd =
        (ZMod.castHom (hcard ▸ dvd_mul_left n m) (ZMod n))
          (CyclicLineCoordinates.coordinates ℓ).toAdd
  exact RingHom.congr_fun (Subsingleton.elim _ _) _

end Feit.CyclicLineCRTCoordinates
