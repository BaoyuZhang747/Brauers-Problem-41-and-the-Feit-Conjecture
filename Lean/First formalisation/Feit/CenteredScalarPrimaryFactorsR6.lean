import Feit.CenteredScalarBlockExtensionR6

/-! Under the actual source nonidentity condition, the two scalar colors are
distinct. Each surviving generalized kernel profile and primary partition of
the original mapped z*blockHom(u) is exactly that of its actual centered factor.
No Green coefficient, character value or conjugacy label is supplied. -/

noncomputable section
open scoped BigOperators Classical Matrix
set_option backward.isDefEq.respectTransparency false
universe v

namespace Feit.CenteredScalarPrimaryFactorsR6
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open CenteredLinearScalarElementR5 CenteredScalarCentralizerPairR6
open CenteredScalarFiberCoordinatesR5 WeightedZeroGradeBlocksR3
open CenteredScalarBlockProfilesR6 CenteredScalarBlockExtensionR6
open MatrixEigenKernelCoefficientsR3 MatrixPrimaryPartitionR3

variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (s₀ : S)

theorem color_values (b : Weight (color lengths s₀)) : b.val = 0 ∨ b.val = 1 := by
  obtain ⟨i, hi⟩ := b.property
  by_cases h : i.1 = s₀
  · right
    simpa [color, h] using hi.symm
  · left
    simpa [color, h] using hi.symm

theorem fiberScalar_injective (x : Kˣ) (hx : x ≠ 1) :
    Function.Injective (fiberScalar K lengths s₀ x) := by
  intro b c he
  have hxv : (x : K) ≠ 1 := fun h => hx (Units.ext h)
  apply Subtype.ext
  rcases color_values lengths s₀ b with hb | hb <;>
    rcases color_values lengths s₀ c with hc | hc
  · exact hb.trans hc.symm
  · exfalso
    have h : (1 : K) = (x : K) := by simpa [fiberScalar, hb, hc] using he
    exact hxv h.symm
  · exfalso
    have h : (x : K) = 1 := by simpa [fiberScalar, hb, hc] using he
    exact hxv h
  · exact hb.trans hc.symm

variable (L : Type v) [Field L] (e : K →+* L)

theorem mapped_fiberScalar_injective (x : Kˣ) (hx : x ≠ 1) :
    Function.Injective (fun b => e (fiberScalar K lengths s₀ x b)) :=
  e.injective.comp (fiberScalar_injective K lengths s₀ x hx)

theorem profile_at_fiber (x : Kˣ) (hx : x ≠ 1)
    (u : ProductFirst K lengths s₀) (b : Weight (color lengths s₀)) (r : ℕ) :
    profile (((scalarHom K lengths s₀ x * (blockHom K lengths s₀ u).val).val).map e)
      (e (fiberScalar K lengths s₀ x b)) r = profile (u b).val.val 1 r := by
  rw [shifted_block_profile_embedding]
  change (∑ c, if e (fiberScalar K lengths s₀ x b) = e (fiberScalar K lengths s₀ x c)
    then profile (u c).val.val 1 r else 0) = _
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hcb
    apply if_neg
    intro h
    exact hcb ((mapped_fiberScalar_injective K lengths s₀ L e x hx h).symm)
  · simp

variable (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v, v})

theorem primaryPartition_at_fiber (x : Kˣ) (hx : x ≠ 1)
    (u : ProductFirst K lengths s₀) (b : Weight (color lengths s₀)) :
    primaryPartition hJordan
      (((scalarHom K lengths s₀ x * (blockHom K lengths s₀ u).val).val).map e)
      (e (fiberScalar K lengths s₀ x b)) =
        primaryPartition hJordan (((u b).val.val).map e) 1 := by
  apply primaryPartition_eq_of_profiles
  intro r
  rw [profile_at_fiber K lengths s₀ L e x hx]
  simpa only [map_one] using
    (MatrixEigenKernelExtensionR3.profile_embedding e (u b).val.val 1 r).symm

theorem primaryPartition_at_chosen (x : Kˣ) (hx : x ≠ 1)
    (u : ProductFirst K lengths s₀) (b : Weight (color lengths s₀)) (hb : b.val = 1) :
    primaryPartition hJordan
      (((scalarHom K lengths s₀ x * (blockHom K lengths s₀ u).val).val).map e)
      (e (x : K)) = primaryPartition hJordan (((u b).val.val).map e) 1 := by
  simpa only [fiberScalar, hb, if_true] using
    primaryPartition_at_fiber K lengths s₀ L e hJordan x hx u b

theorem primaryPartition_at_remaining (x : Kˣ) (hx : x ≠ 1)
    (u : ProductFirst K lengths s₀) (b : Weight (color lengths s₀)) (hb : b.val = 0) :
    primaryPartition hJordan
      (((scalarHom K lengths s₀ x * (blockHom K lengths s₀ u).val).val).map e)
      1 = primaryPartition hJordan (((u b).val.val).map e) 1 := by
  simpa [fiberScalar, hb] using
    primaryPartition_at_fiber K lengths s₀ L e hJordan x hx u b

end Feit.CenteredScalarPrimaryFactorsR6
