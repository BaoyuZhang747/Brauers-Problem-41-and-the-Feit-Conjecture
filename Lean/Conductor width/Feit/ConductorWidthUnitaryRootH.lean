import Feit.ConductorWidthUnitaryRootWeyl

/-! The diagonal square of the hyperbolic Weyl word acts by minus one
on both noncentral Heisenberg coordinates. Its commutators recover the
whole Heisenberg group modulo the already contained center. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2
variable (q : ℕ) [Fact q.Prime]

def flipCoordinates (u : H q) : H q := ⟨-u.x, -u.y, u.z⟩

theorem entryA_flip (u : H q) : entryA q (flipCoordinates q u) = -entryA q u := by
  simp only [entryA, flipCoordinates, map_neg]
  ring

theorem entryB_flip (u : H q) : entryB q (flipCoordinates q u) = entryB q u := by
  unfold entryB
  rw [entryA_flip]
  simp only [flipCoordinates, map_neg]
  ring

theorem signElement_conjugate (hq : Admissible q) (u : H q) :
    signElement q hq * reversingHeisenberg q hq u * (signElement q hq)⁻¹ =
      reversingHeisenberg q hq (flipCoordinates q u) := by
  rw [signElement_inv]
  apply Subtype.ext
  apply Units.ext
  change (signElement q hq).val.val * rawMatrix q u * (signElement q hq).val.val =
    rawMatrix q (flipCoordinates q u)
  rw [signElement_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rawMatrix, entryA_flip, entryB_flip, Matrix.mul_apply,
      Fin.sum_univ_three, -sigma_apply]

theorem normal_contains_heisenberg (hq : Admissible q)
    (N : Subgroup (reversingSU3 q)) [N.Normal]
    (hc : reversingHeisenberg q hq (centralGenerator q).val ∈ N)
    (u : H q) : reversingHeisenberg q hq u ∈ N := by
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    apply two_ne_zero q hq
    simpa only [map_ofNat, map_zero] using congrArg (castF q) h
  let v : H q := ⟨-u.x / 2, -u.y / 2, 0⟩
  let w : H q := flipCoordinates q v * v⁻¹
  have hs := signElement_mem q hq N hc
  have hw : reversingHeisenberg q hq w ∈ N := by
    change reversingHeisenberg q hq (flipCoordinates q v * v⁻¹) ∈ N
    rw [map_mul, map_inv, ← signElement_conjugate]
    have hi := Subgroup.Normal.conj_mem (inferInstance : N.Normal)
      (signElement q hq)⁻¹ (N.inv_mem hs) (reversingHeisenberg q hq v)
    simpa only [mul_assoc] using N.mul_mem hs hi
  have hcorr : u * w⁻¹ ∈ C q := by
    constructor
    · change u.x + -(w.x) = 0
      dsimp [w, v, flipCoordinates]
      field_simp [htwo]
      ring
    · change u.y + -(w.y) = 0
      dsimp [w, v, flipCoordinates]
      field_simp [htwo]
      ring
  have hcN := normal_contains_central q hq N hc ⟨u * w⁻¹, hcorr⟩
  have he : u = (u * w⁻¹) * w := by group
  rw [he, map_mul]
  exact N.mul_mem hcN hw

end Feit.ConductorWidthUnitaryHeisenberg
