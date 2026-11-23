import Feit.TwistedCenterDimension
import Feit.TwistedGroupAlgebraUnits
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Coset coordinates over the actual center

The construction uses representatives of the actual quotient by the radical.
Its coefficient formula proves freeness; no rank or simple-component theorem
is included as an input.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains ProjectiveObstruction
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {P K : Type*} [CommGroup P] [Fintype P] [DecidableEq P] [Field K]
variable (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)

def representative (q : P ⧸ radical f hf) : P := q.out

omit [Fintype P] [DecidableEq P] in
@[simp] theorem representative_mk (q : P ⧸ radical f hf) :
    QuotientGroup.mk' (radical f hf) (representative f hf q) = q :=
  Quotient.out_eq' q

omit [Fintype P] [DecidableEq P] in
theorem residue_mem_iff (x : P) (q : P ⧸ radical f hf) :
    x * (representative f hf q)⁻¹ ∈ radical f hf ↔
      QuotientGroup.mk' (radical f hf) x = q := by
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' (radical f hf) (x * (representative f hf q)⁻¹) = 1 ↔ _
  rw [map_mul, map_inv, representative_mk, mul_inv_eq_one]

theorem algebra_mul_basis_coefficient (A : algebra f hf hn) (y x : P) :
    (A * basisElement f hf hn y).val x 1 =
      A.val (x * y⁻¹) 1 * (f (x * y⁻¹) y : K) := by
  obtain ⟨a, rfl⟩ := element_surjective f hf hn A
  change (encode f a * regular f y) x 1 = _
  have h := encode_mul_regular_first_column f hn a (x * y⁻¹) y
  simpa only [inv_mul_cancel_right, element, encode_first_column f hn] using h

theorem central_coefficient_zero_off (z : Subalgebra.center K (algebra f hf hn))
    (x : P) (hx : x ∉ radical f hf) : z.val.val x 1 = 0 := by
  obtain ⟨a, ha⟩ := element_surjective f hf hn z.val
  have hz : element f hf hn a ∈ Subalgebra.center K (algebra f hf hn) :=
    ha.symm ▸ z.property
  rw [← ha]
  exact (encode_first_column f hn a x).trans
    ((element_mem_center_iff_zero_off_radical f hf hn a).mp hz x hx)

/-- The actual center-linear combination of the chosen coset basis units. -/
def cosetSum : ((P ⧸ radical f hf) → Subalgebra.center K (algebra f hf hn)) →ₗ[
    Subalgebra.center K (algebra f hf hn)] algebra f hf hn where
  toFun b := ∑ q, b q • basisElement f hf hn (representative f hf q)
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r b := by simp [Finset.smul_sum, smul_smul]

theorem cosetSum_coefficient
    (b : (P ⧸ radical f hf) → Subalgebra.center K (algebra f hf hn)) (x : P) :
    (cosetSum f hf hn b).val x 1 =
      (b (QuotientGroup.mk' (radical f hf) x)).val.val
        (x * (representative f hf (QuotientGroup.mk' (radical f hf) x))⁻¹) 1 *
        (f (x * (representative f hf (QuotientGroup.mk' (radical f hf) x))⁻¹)
          (representative f hf (QuotientGroup.mk' (radical f hf) x)) : K) := by
  change ((algebra f hf hn).val
    (∑ q, (b q).val * basisElement f hf hn (representative f hf q))) x 1 = _
  rw [map_sum]
  simp only [Matrix.sum_apply]
  change (∑ q, ((b q).val * basisElement f hf hn (representative f hf q)).val x 1) = _
  simp_rw [algebra_mul_basis_coefficient f hf hn]
  apply Finset.sum_eq_single (QuotientGroup.mk' (radical f hf) x)
  · intro q _ hq
    have hnot : x * (representative f hf q)⁻¹ ∉ radical f hf := by
      intro hm
      exact hq ((residue_mem_iff f hf x q).mp hm).symm
    rw [central_coefficient_zero_off f hf hn (b q) _ hnot, zero_mul]
  · simp

theorem cosetSum_injective : Function.Injective (cosetSum f hf hn) := by
  intro a b h
  funext q
  apply centerCoordinates_injective f hf hn
  funext r
  have hq : QuotientGroup.mk' (radical f hf)
      ((r : P) * representative f hf q) = q := by
    rw [map_mul, representative_mk,
      show QuotientGroup.mk' (radical f hf) (r : P) = 1 from
        (QuotientGroup.eq_one_iff _).mpr r.property, one_mul]
  have hh := congrArg (fun A : algebra f hf hn =>
    A.val ((r : P) * representative f hf q) 1) h
  rw [cosetSum_coefficient, cosetSum_coefficient, hq] at hh
  simp only [mul_inv_cancel_right] at hh
  exact mul_right_cancel₀ (Units.ne_zero _) hh

/-- The actual central coefficient belonging to one radical coset. -/
def cosetCoefficient (a : P → K) (q : P ⧸ radical f hf) :
    Subalgebra.center K (algebra f hf hn) :=
  (centerCoordinateEquiv f hf hn).symm
    (fun r : radical f hf => a ((r : P) * representative f hf q) /
      (f r (representative f hf q) : K))

theorem cosetCoefficient_apply (a : P → K) (q : P ⧸ radical f hf) (r : radical f hf) :
    (cosetCoefficient f hf hn a q).val.val r 1 =
      a ((r : P) * representative f hf q) / (f r (representative f hf q) : K) :=
  congrArg (fun v : radical f hf → K => v r)
    ((centerCoordinateEquiv f hf hn).apply_symm_apply _)

theorem cosetSum_cosetCoefficient (a : P → K) :
    cosetSum f hf hn (cosetCoefficient f hf hn a) = element f hf hn a := by
  apply (coordinateEquiv f hf hn).symm.injective
  funext x
  change (cosetSum f hf hn (cosetCoefficient f hf hn a)).val x 1 = encode f a x 1
  rw [cosetSum_coefficient, encode_first_column f hn]
  let q : P ⧸ radical f hf := QuotientGroup.mk' (radical f hf) x
  let r : radical f hf := ⟨x * (representative f hf q)⁻¹,
    (residue_mem_iff f hf x q).mpr rfl⟩
  change (cosetCoefficient f hf hn a q).val.val r 1 *
    (f r (representative f hf q) : K) = a x
  rw [cosetCoefficient_apply, div_mul_cancel₀ _ (Units.ne_zero _)]
  simp only [r, inv_mul_cancel_right]

theorem cosetSum_surjective : Function.Surjective (cosetSum f hf hn) := by
  intro A
  obtain ⟨a, rfl⟩ := element_surjective f hf hn A
  exact ⟨cosetCoefficient f hf hn a, cosetSum_cosetCoefficient f hf hn a⟩

/-- A literal free module decomposition over the actual center, indexed by
the actual quotient by the cocycle radical. -/
def centerModuleEquiv :
    ((P ⧸ radical f hf) → Subalgebra.center K (algebra f hf hn)) ≃ₗ[
      Subalgebra.center K (algebra f hf hn)] algebra f hf hn :=
  LinearEquiv.ofBijective (cosetSum f hf hn)
    ⟨cosetSum_injective f hf hn, cosetSum_surjective f hf hn⟩

/-- The coset representatives give an actual basis over the center. -/
def centerBasis : Module.Basis (P ⧸ radical f hf)
    (Subalgebra.center K (algebra f hf hn)) (algebra f hf hn) :=
  Module.Basis.ofEquivFun (centerModuleEquiv f hf hn).symm

theorem free_over_center :
    Module.Free (Subalgebra.center K (algebra f hf hn)) (algebra f hf hn) :=
  Module.Free.of_basis (centerBasis f hf hn)

/-- The rank is the actual radical index, derived from the constructed basis. -/
theorem finrank_over_center :
    Module.finrank (Subalgebra.center K (algebra f hf hn)) (algebra f hf hn) =
      Nat.card (P ⧸ radical f hf) := by
  let : Nontrivial (Subalgebra.center K (algebra f hf hn)) :=
    (centerCoordinateEquiv f hf hn).symm.injective.nontrivial
  let : StrongRankCondition (Subalgebra.center K (algebra f hf hn)) :=
    commRing_strongRankCondition (Subalgebra.center K (algebra f hf hn))
  rw [Module.finrank_eq_card_basis (centerBasis f hf hn), Nat.card_eq_fintype_card]

end Feit.TwistedGroupAlgebra
