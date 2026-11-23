import Feit.SL2BruhatCoordinatesR19
import Feit.MarkedSpecialLinearAutomorphismsR6
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The actual eight-element field and its coefficient Frobenius on SL(2).
This is a concrete model; no identification with a G2 fixed group is asserted. -/

noncomputable section
namespace Feit.G2F8CoefficientActionR26

abbrev F8 := GaloisField 2 3
abbrev Galois := F8 ≃ₐ[ZMod 2] F8
abbrev SL := Matrix.SpecialLinearGroup (Fin 2) F8
abbrev C3 := Multiplicative (ZMod 3)

theorem field_card : Nat.card F8 = 8 := by
  simpa only [show 2 ^ 3 = 8 by decide] using GaloisField.card 2 3 (by decide)

def frobenius : Galois := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F8

theorem frobenius_apply (x : F8) : frobenius x = x ^ 2 := by
  change x ^ Fintype.card (ZMod 2) = x ^ 2
  rw [ZMod.card]

theorem frobenius_order : orderOf frobenius = 3 := by
  rw [frobenius, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  exact GaloisField.finrank 2 (by decide)

theorem galois_card : Nat.card Galois = 3 := by
  rw [IsGalois.card_aut_eq_finrank]
  exact GaloisField.finrank 2 (by decide)

theorem frobenius_generates (σ : Galois) : σ ∈ Subgroup.zpowers frobenius := by
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (ZMod 2) F8).surjective σ
  rw [← hi]
  exact Subgroup.npow_mem_zpowers frobenius i.val

def cyclicEquiv : C3 ≃* Galois :=
  zmodMulEquivOfGenerator frobenius_generates galois_card

@[simp] theorem cyclicEquiv_generator : cyclicEquiv (Multiplicative.ofAdd 1) = frobenius :=
  zmodMulEquivOfGenerator_apply_ofAdd_one frobenius_generates galois_card

def coefficientAction : Galois →* MulAut SL where
  toFun σ := LinearCoefficientAutomorphismsR3.specialLinear σ.toRingEquiv
  map_one' := by
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    ext i j
    rfl
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    ext i j
    rfl

theorem coefficientAction_entry (σ : Galois) (g : SL) (i j : Fin 2) :
    coefficientAction σ g i j = σ (g i j) := rfl

theorem coefficientAction_unipotent (σ : Galois) (x : F8) :
    coefficientAction σ (MatrixNormCarrier.unipotent x) =
      MatrixNormCarrier.unipotent (σ x) := by
  apply Subtype.ext
  ext i j
  change σ ((!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) F8) i j) =
    (!![1, σ x; 0, 1] : Matrix (Fin 2) (Fin 2) F8) i j
  fin_cases i <;> fin_cases j <;> simp

theorem coefficientAction_injective : Function.Injective coefficientAction := by
  intro σ τ h
  apply AlgEquiv.ext
  intro x
  have hx := congrArg (fun f : MulAut SL => f (MatrixNormCarrier.unipotent x) 0 1) h
  change σ x = τ x at hx
  exact hx

theorem coefficient_frobenius_order : orderOf (coefficientAction frobenius) = 3 := by
  rw [orderOf_injective coefficientAction coefficientAction_injective, frobenius_order]

end Feit.G2F8CoefficientActionR26
