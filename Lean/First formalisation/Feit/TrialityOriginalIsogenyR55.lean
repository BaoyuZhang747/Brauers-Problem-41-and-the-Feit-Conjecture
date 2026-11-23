import Feit.CommutingFixedRestrictionR12
import Mathlib.Data.Fintype.Card

/-! The original simply-connected to adjoint isogeny on fixed points.
The actual isogeny, its finite kernel, and its two Frobenius squares are
the precise established inputs. The fixed-point isomorphism and its prime
Frobenius compatibility are deductions, not supplied identifications.
Odd characteristic uses the literal three-cycle on the nonidentity kernel;
characteristic two uses the trivial point kernel. No general H1 theory is built. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalIsogenyR55
open SkewFixedPoints CommutingFixedRestrictionR12

section FiniteKernel
variable {K : Type*} [Group K] [Finite K]

private theorem lang_surjective (F : K →* K)
    (hfix : ∀ z, F z = z → z = 1) :
    Function.Surjective (fun z : K => z⁻¹ * F z) := by
  apply Finite.surjective_of_injective
  intro x y h
  change x⁻¹ * F x = y⁻¹ * F y at h
  have hfixed : F (y * x⁻¹) = y * x⁻¹ := by
    rw [map_mul, map_inv]
    calc
      F y * (F x)⁻¹ = y * (y⁻¹ * F y) * (x * (x⁻¹ * F x))⁻¹ := by group
      _ = y * (x⁻¹ * F x) * (x * (x⁻¹ * F x))⁻¹ := by rw [h]
      _ = y * x⁻¹ := by group
  exact (mul_inv_eq_one.mp (hfix _ hfixed)).symm
end FiniteKernel

variable {A B : Type*} [Group A] [Group B]
  (pi : A →* B) (F : A →* A) (G : B →* B)
  (hF : ∀ x, pi (F x) = G (pi x))

private def kernelF : pi.ker →* pi.ker where
  toFun z := ⟨F z.val, by
    change pi (F z.val) = 1
    rw [hF, z.property, map_one]⟩
  map_one' := Subtype.ext (map_one F)
  map_mul' x y := Subtype.ext (map_mul F x.val y.val)

def fixedMap : fixedSubgroup F →* fixedSubgroup G where
  toFun x := ⟨pi x.val, by
    change G (pi x.val) = pi x.val
    rw [← hF, x.property]
    rfl⟩
  map_one' := Subtype.ext (map_one pi)
  map_mul' x y := Subtype.ext (map_mul pi x.val y.val)

@[simp] theorem fixedMap_val (x : fixedSubgroup F) :
    (fixedMap pi F G hF x).val = pi x.val := rfl

theorem fixedMap_bijective [Finite pi.ker] (hpi : Function.Surjective pi)
    (hfix : ∀ z, pi z = 1 → F z = z → z = 1) :
    Function.Bijective (fixedMap pi F G hF) := by
  constructor
  · intro x y h
    have hp : pi x.val = pi y.val := congrArg Subtype.val h
    have hk : pi (x.val * y.val⁻¹) = 1 := by rw [map_mul, map_inv, hp, mul_inv_cancel]
    have hf : F (x.val * y.val⁻¹) = x.val * y.val⁻¹ := by
      rw [map_mul, map_inv, x.property, y.property]
      rfl
    exact Subtype.ext (mul_inv_eq_one.mp (hfix _ hk hf))
  · intro y
    obtain ⟨a, ha⟩ := hpi y.val
    let z : pi.ker := ⟨a⁻¹ * F a, by
      change pi (a⁻¹ * F a) = 1
      rw [map_mul, map_inv, hF, ha, y.property, MonoidHom.id_apply, inv_mul_cancel]⟩
    have hkernel : ∀ t : pi.ker, kernelF pi F G hF t = t → t = 1 := by
      intro t ht
      exact Subtype.ext (hfix t.val t.property (congrArg Subtype.val ht))
    obtain ⟨t, ht⟩ := lang_surjective (kernelF pi F G hF) hkernel z
    have htval : t.val⁻¹ * F t.val = a⁻¹ * F a := congrArg Subtype.val ht
    have hfixed : F (a * t.val⁻¹) = a * t.val⁻¹ := by
      rw [map_mul, map_inv]
      calc
        F a * (F t.val)⁻¹ = a * (a⁻¹ * F a) * (F t.val)⁻¹ := by group
        _ = a * (t.val⁻¹ * F t.val) * (F t.val)⁻¹ := by rw [htval]
        _ = a * t.val⁻¹ := by group
    refine ⟨⟨a * t.val⁻¹, hfixed⟩, Subtype.ext ?_⟩
    change pi (a * t.val⁻¹) = y.val
    rw [map_mul, map_inv, t.property, inv_one, mul_one, ha]

def fixedEquiv [Finite pi.ker] (hpi : Function.Surjective pi)
    (hfix : ∀ z, pi z = 1 → F z = z → z = 1) :
    fixedSubgroup F ≃* fixedSubgroup G :=
  MulEquiv.ofBijective (fixedMap pi F G hF) (fixedMap_bijective pi F G hF hpi hfix)

@[simp] theorem fixedEquiv_val [Finite pi.ker] (hpi : Function.Surjective pi)
    (hfix : ∀ z, pi z = 1 → F z = z → z = 1) (x : fixedSubgroup F) :
    (fixedEquiv pi F G hF hpi hfix x).val = pi x.val := rfl

theorem prime_frobenius [Finite pi.ker] (hpi : Function.Surjective pi)
    (hfix : ∀ z, pi z = 1 → F z = z → z = 1)
    (FpA : A →* A) (FpB : B →* B)
    (hcommA : Function.Commute F FpA) (hcommB : Function.Commute G FpB)
    (hbijA : Function.Bijective FpA) (hbijB : Function.Bijective FpB)
    (hFp : ∀ x, pi (FpA x) = FpB (pi x)) (x : fixedSubgroup F) :
    fixedEquiv pi F G hF hpi hfix (automorphism F FpA hcommA hbijA x) =
      automorphism G FpB hcommB hbijB (fixedEquiv pi F G hF hpi hfix x) := by
  apply Subtype.ext
  exact hFp x.val

theorem three_cycle_fixed_kernel (a b c : A)
    (hcensus : ∀ z, pi z = 1 → z = 1 ∨ z = a ∨ z = b ∨ z = c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hFa : F a = b) (hFb : F b = c) (hFc : F c = a) :
    ∀ z, pi z = 1 → F z = z → z = 1 := by
  intro z hz hf
  rcases hcensus z hz with h | h | h | h
  · exact h
  · subst z; exact False.elim (hab (hFa.symm.trans hf).symm)
  · subst z; exact False.elim (hbc (hFb.symm.trans hf).symm)
  · subst z; exact False.elim (hca (hFc.symm.trans hf).symm)

def odd_fixed_equiv [Finite pi.ker] (hpi : Function.Surjective pi)
    (a b c : A)
    (hcensus : ∀ z, pi z = 1 → z = 1 ∨ z = a ∨ z = b ∨ z = c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hFa : F a = b) (hFb : F b = c) (hFc : F c = a) :
    fixedSubgroup F ≃* fixedSubgroup G :=
  fixedEquiv pi F G hF hpi (three_cycle_fixed_kernel pi F a b c hcensus hab hbc hca hFa hFb hFc)

def even_fixed_equiv [Finite pi.ker] (hpi : Function.Surjective pi)
    (hker : ∀ z, pi z = 1 → z = 1) : fixedSubgroup F ≃* fixedSubgroup G :=
  fixedEquiv pi F G hF hpi (fun z hz _ => hker z hz)

end Feit.TrialityOriginalIsogenyR55
