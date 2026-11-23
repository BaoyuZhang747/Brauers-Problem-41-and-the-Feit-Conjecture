import Feit.CuspidalSignedFrobeniusFamilyR29
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Algebra.Group.Units.Hom

/-! Integral recentering of the SAME raw signed family. Only the shift changes;
the inverse-pullback operator, representation and signed multiplicity remain
literal. The original application takes q to be the rational prime power and
b to be the authentic full scalar xi*q^a. No normalized family is an input. -/
noncomputable section
namespace Feit.CuspidalIntegralRecenteringR32
open CuspidalSignedFrobeniusFamilyR29
set_option Elab.async false

variable {K H : Type*} [Field K] [Group H]
  (psi : MulAut H) (f : ℕ) (b xi q : Kˣ) (theta : H → K)
  (a : ℤ) (hb : b = xi * q ^ a)

include hb

theorem scalar_recenter (n : ℤ) : b * q ^ n = xi * q ^ (a + n) := by
  rw [hb, zpow_add, mul_assoc]

/-- Reindex integer shifts while retaining all members of the actual family. -/
def recentered (D : Data K H psi f b q theta) : Data K H psi f xi q theta where
  count := D.count
  degree := D.degree
  dimension := D.dimension
  multiplicity := D.multiplicity
  shift := fun i => a + D.shift i
  representation := D.representation
  inversePullback := D.inversePullback
  covariance := D.covariance
  scalarPower := by
    intro i
    rw [D.scalarPower, ← scalar_recenter b xi q a hb (D.shift i)]
  isotypicTrace := D.isotypicTrace
  signedMultiplicity := D.signedMultiplicity

theorem input_recentered (h : Input K H psi f b q theta) :
    Input K H psi f xi q theta := by
  rcases h with ⟨hzero, hfinite, hf, ⟨D⟩⟩
  exact ⟨hzero, hfinite, hf, ⟨recentered psi f b xi q theta a hb D⟩⟩

section Field
variable {F : Type*} [Field F] [Algebra F K]

theorem root_mem (L : IntermediateField F K)
    (hbL : (b : K) ∈ L) (hqL : (q : K) ∈ L) : (xi : K) ∈ L := by
  have heq : (xi : K) = (b : K) / (q : K) ^ a := by
    apply (eq_div_iff (zpow_ne_zero a q.ne_zero)).2
    have h := congrArg (fun u : Kˣ => (u : K)) hb
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val] using h.symm
  rw [heq]
  exact L.div_mem hbL (L.pow_mem hqL a)

end Field
end Feit.CuspidalIntegralRecenteringR32
