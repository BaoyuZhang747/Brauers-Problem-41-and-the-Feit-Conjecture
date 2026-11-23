import Feit.LocalGlobalCyclotomicAmbient
import Feit.DyadicAmbientArithmetic

/-! The actual common cyclotomic ambient for the odd-cyclotomic-base case of
`exc:local-global-extension`. The extra requested roots have modulus
`lcm 2 (lcm m r)`. The ambient retains the original quotient order m, so its
parameter-power condition is unchanged. Its dyadic decomposition and every
divisibility hypothesis needed by the inertia-image theorem are derived. -/

noncomputable section
namespace Feit.LocalGlobalCyclotomicAmbient

variable (A : Type*) [Group A]
  (K : IntermediateField ℚ ℂ) (t : cyclotomicClosure) (m r : ℕ)

/-- A common ambient whose actual index is even and divisible by the base
cyclotomic index. All character and parameter data are inherited literally. -/
structure DyadicAmbient extends Ambient A K t m where
  two_dvd_index : 2 ∣ index
  base_index_dvd : r ∣ index

/-- Enlarge the proved common ambient by the required root modulus, then keep
the original quotient order in its typed packet. -/
def chooseDyadicAmbient [Finite A] (hK : HasCyclotomicConductor K)
    (hm : 0 < m) (hr : 0 < r) : DyadicAmbient A K t m r := by
  let D := chooseAmbient A K t (DyadicAmbientArithmetic.requestedModulus m r)
    hK (DyadicAmbientArithmetic.requestedModulus_pos hm hr)
  exact {
    index := D.index
    index_pos := D.index_pos
    quotient_order_dvd := (DyadicAmbientArithmetic.left_dvd_requestedModulus m r).trans
      D.quotient_order_dvd
    exponent_dvd := D.exponent_dvd
    base_le := D.base_le
    parameter_mem := D.parameter_mem
    two_dvd_index := (DyadicAmbientArithmetic.two_dvd_requestedModulus m r).trans
      D.quotient_order_dvd
    base_index_dvd := (DyadicAmbientArithmetic.right_dvd_requestedModulus m r).trans
      D.quotient_order_dvd }

/-- Source-facing choice for a field contained in the stated odd cyclotomic
base. In particular, apply this with `K = cyclotomicField r` and `le_rfl`.
The conductor is derived from this actual field inclusion. -/
def chooseForOddBase [Finite A] (hm : 0 < m) (hr : Odd r)
    (hKr : K ≤ cyclotomicField r) : DyadicAmbient A K t m r :=
  chooseDyadicAmbient A K t m r ⟨r, hr.pos, hKr⟩ hm hr.pos

namespace DyadicAmbient

variable {A K t m r} (D : DyadicAmbient A K t m r)

def height : ℕ := DyadicAmbientArithmetic.height D.index

def oddPart : ℕ := DyadicAmbientArithmetic.oddPart D.index

theorem index_decomposition : D.index = 2 ^ (D.height + 1) * D.oddPart :=
  DyadicAmbientArithmetic.index_eq D.index_pos D.two_dvd_index

theorem oddPart_odd : Odd D.oddPart :=
  DyadicAmbientArithmetic.oddPart_odd D.index_pos

theorem oddPart_pos : 0 < D.oddPart :=
  DyadicAmbientArithmetic.oddPart_pos D.index_pos

theorem ordProj_dvd_index : ordProj[2] m ∣ D.index :=
  DyadicAmbientArithmetic.ordProj_dvd_of_dvd D.quotient_order_dvd

theorem padic_power_dvd_index : 2 ^ padicValNat 2 m ∣ D.index :=
  DyadicAmbientArithmetic.padic_power_dvd_of_dvd D.quotient_order_dvd

/-- The complete numerical input to relative dyadic inertia, obtained from
the chosen ambient rather than supplied as an assumption. -/
theorem inertia_arithmetic : 0 < D.index ∧ r ∣ D.index ∧ m ∣ D.index ∧
    D.index = 2 ^ (D.height + 1) * D.oddPart ∧ Odd D.oddPart ∧
    0 < D.oddPart ∧ ordProj[2] m ∣ D.index ∧ 2 ^ padicValNat 2 m ∣ D.index :=
  ⟨D.index_pos, D.base_index_dvd, D.quotient_order_dvd,
    D.index_decomposition, D.oddPart_odd, D.oddPart_pos,
    D.ordProj_dvd_index, D.padic_power_dvd_index⟩

end DyadicAmbient
end Feit.LocalGlobalCyclotomicAmbient
