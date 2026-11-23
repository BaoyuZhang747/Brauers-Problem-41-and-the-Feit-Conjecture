import Feit.ExtensionGaloisCocycle
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! A genuine crossed cocycle is determined by its values on a kernel and
one lift of a generator of the cyclic quotient. This is the Galois matching
step of cyclic norm matching; no field generator is assumed constructed here. -/

namespace Feit.CyclicNormCocycle

variable {Γ Q L : Type*} [Group Γ] [Group Q] [Group L]
    (u : Γ →* MulAut L) (a b : Γ → L)

def IsCocycle (c : Γ → L) : Prop :=
  ∀ σ τ, c (σ * τ) = c σ * u σ (c τ)

theorem one_eq_one (ha : IsCocycle u a) : a 1 = 1 := by
  have h := ha 1 1
  simp only [one_mul, map_one, MulAut.one_apply] at h
  exact (mul_left_cancel (a := a 1) (show a 1 * a 1 = a 1 * 1 by simpa using h.symm))

/-- The equality locus of two crossed cocycles for the same action is
an actual subgroup, including its inverse closure. -/
def agreement (ha : IsCocycle u a) (hb : IsCocycle u b) : Subgroup Γ where
  carrier := {σ | a σ = b σ}
  one_mem' := by
    change a 1 = b 1
    rw [one_eq_one u a ha, one_eq_one u b hb]
  mul_mem' := by
    intro σ τ hσ hτ
    change a (σ * τ) = b (σ * τ)
    rw [ha, hb, hσ, hτ]
  inv_mem' := by
    intro σ hσ
    change a σ⁻¹ = b σ⁻¹
    apply (u σ).injective
    apply mul_left_cancel (a := a σ)
    calc
      a σ * u σ (a σ⁻¹) = a (σ * σ⁻¹) := (ha σ σ⁻¹).symm
      _ = 1 := by rw [mul_inv_cancel, one_eq_one u a ha]
      _ = b (σ * σ⁻¹) := by rw [mul_inv_cancel, one_eq_one u b hb]
      _ = b σ * u σ (b σ⁻¹) := hb σ σ⁻¹
      _ = a σ * u σ (b σ⁻¹) := by rw [hσ]

/-- Equality on the kernel and on a single generator lift gives equality
on every element, with the same original cocycles. -/
theorem eq_of_generator_and_kernel
    (ha : IsCocycle u a) (hb : IsCocycle u b)
    (π : Γ →* Q) (τ : Γ) (hgen : Subgroup.zpowers (π τ) = ⊤)
    (hτ : a τ = b τ) (hker : ∀ σ, π σ = 1 → a σ = b σ) : a = b := by
  let P := agreement u a b ha hb
  have hτP : τ ∈ P := hτ
  funext σ
  have hmem : π σ ∈ Subgroup.zpowers (π τ) := by rw [hgen]; trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hδ : τ ^ (-k) * σ ∈ P := by
    apply hker
    rw [map_mul, map_zpow, zpow_neg, hk, inv_mul_cancel]
  have hprod := P.mul_mem (P.zpow_mem hτP k) hδ
  have hresult : σ ∈ P := by
    simpa only [zpow_neg, ← mul_assoc, mul_inv_cancel, one_mul] using hprod
  exact hresult

end Feit.CyclicNormCocycle
namespace Feit.CyclicNormCocycle

variable {Γ Q L X Y : Type*} [CommGroup Γ] [Group Q] [CommGroup L]
    [Torsor L X] [Torsor L Y] (u : Γ →* MulAut L)
    (v : Γ →* Equiv.Perm X) (w : Γ →* Equiv.Perm Y)

/-- The corresponding statement for displacements of two actual torsor
points. Kernel fixedness and one matching generator return suffice. -/
theorem displacement_eq_of_generator_and_kernel
    (hv : ExtensionGaloisCocycle.Compatible u v)
    (hw : ExtensionGaloisCocycle.Compatible u w)
    (x : X) (y : Y) (π : Γ →* Q) (τ : Γ)
    (hgen : Subgroup.zpowers (π τ) = ⊤)
    (hτ : ExtensionGaloisCocycle.displacement (L := L) v x τ =
      ExtensionGaloisCocycle.displacement (L := L) w y τ)
    (hkerX : ∀ σ, π σ = 1 → v σ x = x)
    (hkerY : ∀ σ, π σ = 1 → w σ y = y) :
    ExtensionGaloisCocycle.displacement (L := L) v x =
      ExtensionGaloisCocycle.displacement (L := L) w y := by
  apply eq_of_generator_and_kernel u _ _
    (ExtensionGaloisCocycle.displacement_cocycle u v hv x)
    (ExtensionGaloisCocycle.displacement_cocycle u w hw y) π τ hgen hτ
  intro σ hσ
  rw [(ExtensionGaloisCocycle.fixed_iff_displacement_one v x σ).mp (hkerX σ hσ),
    (ExtensionGaloisCocycle.fixed_iff_displacement_one w y σ).mp (hkerY σ hσ)]

end Feit.CyclicNormCocycle
