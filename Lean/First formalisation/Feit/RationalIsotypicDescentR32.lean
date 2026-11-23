import Feit.MultiplicityOneSelectionR6
import Feit.RepresentationRangeBaseChangeR19
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Algebra.Algebra.RestrictScalars

/-! A rational character projector on an actual rational ambient module.
Its rational range complexifies to the SAME selected isotypic representation.
Neither a rational form of the constituent nor a splitting theorem is an input. -/
noncomputable section
open scoped TensorProduct BigOperators Classical
namespace Feit.RationalIsotypicDescentR32
open Representation IsotypicStabilizerTraceR2 MultiplicityOneSelectionR6
set_option Elab.async false

variable {A V W : Type} [Group A] [Finite A]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (N : Subgroup A) [N.Normal] (chi : Irr N)
  (hchi : ∀ n : N, ∃ c : ℚ, chi n = (c : ℂ))
  (rho : Representation ℚ A V) (sigma : Representation ℂ A W)
  (E : Representation.Equiv (IntegralReduction.baseChange (k := ℂ) rho) sigma)
  (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)

local instance subgroupFintype : Fintype N := Fintype.ofFinite N

def rationalValue (n : N) : ℚ := Classical.choose (hchi n)

theorem rationalValue_cast (n : N) :
    (rationalValue N chi hchi n : ℂ) = chi n := (Classical.choose_spec (hchi n)).symm

def rationalOperator : Module.End ℚ V :=
  (rationalValue N chi hchi 1 / (Nat.card N : ℚ)) •
    ∑ n : N, rationalValue N chi hchi n⁻¹ • rho n

def scalarEmbedding :
    letI : Module ℚ W := Module.restrictScalars ℚ ℂ W
    V →ₗ[ℚ] W := by
  letI : Module ℚ W := Module.restrictScalars ℚ ℂ W
  letI : IsScalarTower ℚ ℂ W := IsScalarTower.restrictScalars ℚ ℂ W
  exact (E.toLinearEquiv.restrictScalars ℚ).toLinearMap.comp (TensorProduct.mk ℚ ℂ V 1)

theorem scalarEmbedding_injective : Function.Injective (scalarEmbedding rho sigma E) := by
  intro x y h
  have ht : (1 : ℂ) ⊗ₜ[ℚ] x = 1 ⊗ₜ[ℚ] y := E.injective h
  apply sub_eq_zero.mp
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := ℚ) (M := V)
    (A := ℂ) (x - y)).mp
  rw [TensorProduct.tmul_sub]
  exact sub_eq_zero.mpr ht

theorem scalarEmbedding_action (a : A) (v : V) :
    scalarEmbedding rho sigma E (rho a v) = sigma a (scalarEmbedding rho sigma E v) := by
  exact LinearMap.congr_fun (E.isIntertwining' a) ((1 : ℂ) ⊗ₜ[ℚ] v)

/-- The rational weighted sum maps term by term to the accepted complex projector. -/
theorem scalarEmbedding_projector (v : V) :
    scalarEmbedding rho sigma E (rationalOperator N chi hchi rho v) =
      projector sigma N chi (scalarEmbedding rho sigma E v) := by
  letI : Module ℚ W := Module.restrictScalars ℚ ℂ W
  letI : IsScalarTower ℚ ℂ W := IsScalarTower.restrictScalars ℚ ℂ W
  have hreal : chi.realization.representation.character = (chi : N → ℂ) :=
    chi.realization_character
  unfold rationalOperator projector IsotypicCharacterProjectorR2.operator
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    scalarEmbedding_action, hreal]
  simp only [← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_div, Rat.cast_natCast,
    rationalValue_cast]
  rfl

def complexIntertwiner : IntertwiningMap sigma sigma :=
  ⟨projector sigma N chi, fun a =>
    (projector_commutes sigma N chi (ambientLift N chi hinv a)).symm⟩

theorem complexIntertwiner_idempotent :
    IsIdempotentElem (complexIntertwiner N chi sigma hinv) := by
  apply IntertwiningMap.ext
  exact projector_idempotent sigma N chi

def rationalIntertwiner : IntertwiningMap rho rho where
  toLinearMap := rationalOperator N chi hchi rho
  isIntertwining' a := by
    ext v
    apply scalarEmbedding_injective rho sigma E
    change scalarEmbedding rho sigma E (rationalOperator N chi hchi rho (rho a v)) =
      scalarEmbedding rho sigma E (rho a (rationalOperator N chi hchi rho v))
    rw [scalarEmbedding_projector, scalarEmbedding_action, scalarEmbedding_action,
      scalarEmbedding_projector]
    exact LinearMap.congr_fun ((complexIntertwiner N chi sigma hinv).isIntertwining' a)
      (scalarEmbedding rho sigma E v)

theorem rationalIntertwiner_idempotent :
    IsIdempotentElem (rationalIntertwiner N chi hchi rho sigma E hinv) := by
  apply IntertwiningMap.ext
  ext v
  apply scalarEmbedding_injective rho sigma E
  change scalarEmbedding rho sigma E
    (rationalOperator N chi hchi rho (rationalOperator N chi hchi rho v)) =
      scalarEmbedding rho sigma E (rationalOperator N chi hchi rho v)
  simp only [scalarEmbedding_projector]
  exact LinearMap.congr_fun (projector_idempotent sigma N chi)
    (scalarEmbedding rho sigma E v)

theorem projector_baseChange_apply (t : ℂ ⊗[ℚ] V) :
    E ((rationalOperator N chi hchi rho).baseChange ℂ t) = projector sigma N chi (E t) := by
  refine TensorProduct.induction_on (motive := fun t : ℂ ⊗[ℚ] V =>
    E ((rationalOperator N chi hchi rho).baseChange ℂ t) = projector sigma N chi (E t)) t ?_ ?_ ?_
  · simp
  · intro c v
    change E (c ⊗ₜ[ℚ] rationalOperator N chi hchi rho v) =
      projector sigma N chi (E (c ⊗ₜ[ℚ] v))
    have h := scalarEmbedding_projector N chi hchi rho sigma E v
    change E ((1 : ℂ) ⊗ₜ[ℚ] rationalOperator N chi hchi rho v) =
      projector sigma N chi (E ((1 : ℂ) ⊗ₜ[ℚ] v)) at h
    calc
      E (c ⊗ₜ[ℚ] rationalOperator N chi hchi rho v) =
          c • E ((1 : ℂ) ⊗ₜ[ℚ] rationalOperator N chi hchi rho v) := by
        rw [TensorProduct.tmul_eq_smul_one_tmul c, map_smul]
      _ = c • projector sigma N chi (E ((1 : ℂ) ⊗ₜ[ℚ] v)) := congrArg (c • ·) h
      _ = projector sigma N chi (E (c ⊗ₜ[ℚ] v)) := by
        rw [TensorProduct.tmul_eq_smul_one_tmul c, map_smul, map_smul]
  · intro x y hx hy
    simp only [map_add, hx, hy]

theorem projector_baseChange :
    E.toLinearEquiv.conj ((rationalIntertwiner N chi hchi rho sigma E hinv).toLinearMap.baseChange ℂ) =
      (complexIntertwiner N chi sigma hinv).toLinearMap := by
  ext w
  change E ((rationalOperator N chi hchi rho).baseChange ℂ (E.symm w)) = projector sigma N chi w
  calc
    E ((rationalOperator N chi hchi rho).baseChange ℂ (E.symm w)) =
        projector sigma N chi (E (E.symm w)) :=
      projector_baseChange_apply N chi hchi rho sigma E (E.symm w)
    _ = projector sigma N chi w := by rw [E.apply_symm_apply]

/-- The representation is over Q on the literal rational projector range. -/
def rationalRepresentation : Representation ℚ A
    (LinearMap.range (rationalOperator N chi hchi rho)) :=
  (rationalIntertwiner N chi hchi rho sigma E hinv).range.toRepresentation

def complexRangeEquiv : Representation.Equiv
    (complexIntertwiner N chi sigma hinv).range.toRepresentation
    (selectedRepresentation N chi hinv sigma) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ _) (by
    intro a
    ext v
    rfl)

/-- Actual scalar extension, with the same isotypic component and ambient action. -/
def complexificationEquiv : Representation.Equiv
    (IntegralReduction.baseChange (k := ℂ) (rationalRepresentation N chi hchi rho sigma E hinv))
    (selectedRepresentation N chi hinv sigma) :=
  (RepresentationRangeBaseChangeR19.literalEquiv rho sigma E
    (rationalIntertwiner N chi hchi rho sigma E hinv)
    (rationalIntertwiner_idempotent N chi hchi rho sigma E hinv)
    (complexIntertwiner N chi sigma hinv) (complexIntertwiner_idempotent N chi sigma hinv)
    (projector_baseChange N chi hchi rho sigma E hinv)).trans
      (complexRangeEquiv N chi sigma hinv)

theorem complexification_extends
    (hmult : characterInnerProduct (chi : N → ℂ) (sigma.character ∘ N.subtype) = 1)
    (n : N) :
    (IntegralReduction.baseChange (k := ℂ)
      (rationalRepresentation N chi hchi rho sigma E hinv)).character (n : A) = chi n := by
  rw [Representation.char_iso (complexificationEquiv N chi hchi rho sigma E hinv)]
  exact selected_restriction N chi hinv sigma hmult n

#check complexificationEquiv
#check complexification_extends
end Feit.RationalIsotypicDescentR32
