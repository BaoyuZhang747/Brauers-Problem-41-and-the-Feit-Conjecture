import Feit.ConductorWidthThielAddChar
import Feit.ConductorWidthThielCoordinates
import Feit.ConductorWidthMonomialTrace

/-! Primitive local roots in the actual CRT Fourier factors, including the
literal supported exponent m/n_i in Thiel's original construction. -/

noncomputable section
open scoped Classical BigOperators Function
namespace Feit.ConductorWidth.Thiel
open Monomial

theorem addChar_unit_primitive {n : ℕ} [NeZero n] (ψ : AddChar (ZMod n) ℂ)
    (hψ : Function.Injective ψ) (u : (ZMod n)ˣ) :
    IsPrimitiveRoot (ψ (u : ZMod n)) n := by
  constructor
  · rw [← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  · intro t ht
    have hz : t • (u : ZMod n) = 0 := hψ (by
      simpa only [AddChar.map_nsmul_eq_pow, AddChar.map_zero_eq_one] using ht)
    rw [nsmul_eq_mul, Units.mul_left_eq_zero] at hz
    exact (ZMod.natCast_eq_zero_iff t n).mp hz

variable {I : Type*} [Fintype I] [DecidableEq I] (n : I → ℕ)
    (hcop : Pairwise (Nat.Coprime on n)) [NeZero (∏ i, n i)]

def localPhase (k : ZMod (∏ i, n i)) (i : I) : ℂ :=
  crtLocalAddChar n hcop (phaseAddChar (∏ i, n i)) i
    (ZMod.prodEquivPi n hcop k i)

theorem localPhase_one_primitive (hn : ∀ i, n i ≠ 0) (i : I) :
    IsPrimitiveRoot (localPhase n hcop 1 i) (n i) := by
  letI : NeZero (n i) := ⟨hn i⟩
  have hi := crtLocalAddChar_injective n hcop (phaseAddChar (∏ i, n i))
    (phase_injective (∏ i, n i)) i
  simpa only [localPhase, map_one, Pi.one_apply, Units.val_one] using
    addChar_unit_primitive (crtLocalAddChar n hcop (phaseAddChar (∏ i, n i)) i) hi 1

theorem localPhase_supported_primitive (hpp : ∀ i, IsPrimePow (n i)) (i : I) :
    IsPrimitiveRoot (localPhase n hcop (((∏ j, n j) / n i : ℕ) : ZMod (∏ j, n j)) i)
      (n i) := by
  letI : NeZero (n i) := ⟨(hpp i).ne_zero⟩
  have hi := crtLocalAddChar_injective n hcop (phaseAddChar (∏ i, n i))
    (phase_injective (∏ i, n i)) i
  simpa only [localPhase, map_natCast, Pi.natCast_apply, ZMod.coe_unitOfCoprime] using
    addChar_unit_primitive (crtLocalAddChar n hcop (phaseAddChar (∏ i, n i)) i) hi
      (ZMod.unitOfCoprime ((∏ j, n j) / n i) (supportedExponent_coprime n hcop hpp i))

theorem localPhase_supported_other (hpp : ∀ i, IsPrimePow (n i)) (i j : I)
    (hji : j ≠ i) :
    localPhase n hcop (((∏ k, n k) / n i : ℕ) : ZMod (∏ k, n k)) j = 1 := by
  simp only [localPhase, map_natCast, Pi.natCast_apply,
    supportedExponent_other_zero n hpp i j hji, AddChar.map_zero_eq_one]

end Feit.ConductorWidth.Thiel
