import Feit.ConductorWidthThielRoots

/-! # Binary CRT factorization of the actual Thiel Fourier sum

The sum runs over the literal square-one residue units. The accepted CRT
isomorphism identifies those units with independent signs, so the finite
sum factors into the two terms at each coordinate. No Fourier-value formula
or character-value table is an input.
-/

noncomputable section
open scoped Classical BigOperators Function
namespace Feit.ConductorWidth.Thiel
open Monomial

local instance fourierSignFintype : Fintype QuadraticSigns := Fintype.ofFinite _

theorem sum_quadraticSigns (f : QuadraticSigns → ℂ) :
    (∑ t : QuadraticSigns, f t) = f 1 + f negativeSign := by
  have h : (Finset.univ : Finset QuadraticSigns) = {1, negativeSign} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact quadraticSigns_cases t
  rw [h]
  simp [negativeSign_ne_one, Ne.symm negativeSign_ne_one]

variable {I : Type*} [Fintype I] [DecidableEq I] (n : I → ℕ)
    (hcop : Pairwise (Nat.Coprime on n)) [NeZero (∏ i, n i)]
    (hpp : ∀ i, IsPrimePow (n i)) (hodd : ∀ i, Odd (n i))

local instance fourierUnitIndexFintype : Fintype (Index (∏ i, n i)) := Fintype.ofFinite _

/-- The literal product of the indicated coordinate signs. -/
def coordinateProductSign (S : Finset I) : Sign (∏ i, n i) :=
  ∏ i ∈ S, coordinateSign n hcop hpp hodd i

theorem coordinateProductSign_complex (S : Finset I) (a : Index (∏ i, n i)) :
    ((coordinateProductSign n hcop hpp hodd S a : ℂˣ) : ℂ) =
      ∏ i, if i ∈ S then ((coordinateSign n hcop hpp hodd i a : ℂˣ) : ℂ) else 1 := by
  rw [coordinateProductSign, MonoidHom.finsetProd_apply]
  change ((Units.coeHom ℂ).comp (rootsOfUnity 2 ℂ).subtype)
    (∏ i ∈ S, coordinateSign n hcop hpp hodd i a) = _
  rw [map_prod]
  exact (Fintype.prod_ite_mem S
    (fun i => ((coordinateSign n hcop hpp hodd i a : ℂˣ) : ℂ))).symm

theorem phase_coordinate_factor (k : ZMod (∏ i, n i)) (a : Index (∏ i, n i)) :
    phase (∏ i, n i) (k * (a.val : ZMod (∏ i, n i))) =
      ∏ i, if coordinateSign n hcop hpp hodd i a = 1
        then localPhase n hcop k i else (localPhase n hcop k i)⁻¹ := by
  change phaseAddChar (∏ i, n i) _ = _
  rw [crtAddChar_mul_unit n hcop]
  apply Finset.prod_congr rfl
  intro i _
  rw [unitCRT_apply n hcop, coordinate_reduction n hcop hpp hodd]
  by_cases hi : coordinateSign n hcop hpp hodd i a = 1
  · simp only [hi, if_true, Units.val_one, mul_one, localPhase]
  · simp only [hi, if_false, Units.val_neg, Units.val_one, mul_neg, mul_one,
      AddChar.map_neg_eq_inv, localPhase]

/-- The actual binary Fourier sum is a product of local root sums or
differences, according to the chosen sign support. -/
theorem fourier_factor (k : ZMod (∏ i, n i)) (S : Finset I) :
    fourier (∏ i, n i) k (coordinateProductSign n hcop hpp hodd S) =
      ∏ i, (localPhase n hcop k i +
        (if i ∈ S then (-1 : ℂ) else 1) * (localPhase n hcop k i)⁻¹) := by
  let term : I → QuadraticSigns → ℂ := fun i t =>
    (if t = 1 then localPhase n hcop k i else (localPhase n hcop k i)⁻¹) *
      (if i ∈ S then ((t : ℂˣ) : ℂ) else 1)
  calc
    _ = ∑ a : Index (∏ i, n i), ∏ i, term i (coordinateSign n hcop hpp hodd i a) := by
      simp only [fourier, phase_coordinate_factor n hcop hpp hodd,
        coordinateProductSign_complex n hcop hpp hodd, ← Finset.prod_mul_distrib]
      rfl
    _ = ∏ i, ∑ t : QuadraticSigns, term i t := by
      rw [Fintype.prod_sum]
      apply Fintype.sum_equiv (inversionCRT n hcop hpp hodd).toEquiv
      intro a
      rfl
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [sum_quadraticSigns]
      by_cases hi : i ∈ S <;>
        simp [term, hi, negativeSign, negativeSign_ne_one, mul_comm]

end Feit.ConductorWidth.Thiel
