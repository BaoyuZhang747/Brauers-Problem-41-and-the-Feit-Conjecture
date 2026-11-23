import Feit.CyclicCarrierValueField

/-! Exact field of the original mixed lower character on M=L*Tdelta^2.
The SAME c,u,delta^2 generate M. Primitive values at c,u give the lower
bound; the delta^2 value has B-th power one, giving the upper bound.
No field equality or completed matched pair is supplied as an input. -/
noncomputable section
namespace Feit.E7MixedOriginalNormalFieldR49

theorem original_normal_field {M : Type*} [Group M]
    (line : M →* ℂˣ) (c u d2 : M)
    (hgen : (Subgroup.zpowers c ⊔ Subgroup.zpowers u) ⊔ Subgroup.zpowers d2 = ⊤)
    (B p : ℕ) (hB : 0<B) (hp : 0<p) (hcoprime : B.Coprime p)
    (hc : IsPrimitiveRoot (line c : ℂ) B)
    (hu : IsPrimitiveRoot (line u : ℂ) p)
    (hd : (line d2 : ℂ)^B=1) :
    characterField (fun x => (line x : ℂ))=cyclotomicField (B*p) := by
  let K := cyclotomicField (B*p)
  let L := characterField (fun x => (line x : ℂ))
  have hBL : cyclotomicField B ≤ L := by
    rw [cyclotomicField_eq_adjoin_primitiveRoot hB hc]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact mem_characterField (fun x => (line x : ℂ)) c
  have hpL : cyclotomicField p ≤ L := by
    rw [cyclotomicField_eq_adjoin_primitiveRoot hp hu]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact mem_characterField (fun x => (line x : ℂ)) u
  have hKL : K ≤ L := by
    have he := cyclotomicField_sup hB hp
    rw [hcoprime.lcm_eq_mul] at he
    rw [show K=cyclotomicField B ⊔ cyclotomicField p from he.symm]
    exact sup_le hBL hpL
  have hBK : cyclotomicField B ≤ K := cyclotomicField_le_of_dvd (dvd_mul_right B p)
  have hpK : cyclotomicField p ≤ K := cyclotomicField_le_of_dvd (dvd_mul_left p B)
  let fixedValues : Subgroup M := {
    carrier := {x | (line x : ℂ)∈K}
    one_mem' := by
      change (line 1 : ℂ)∈K
      simpa only [map_one,Units.val_one] using K.one_mem
    mul_mem' := by
      intro x y hx hy
      change (line x : ℂ)∈K at hx
      change (line y : ℂ)∈K at hy
      change (line (x*y) : ℂ)∈K
      simpa only [map_mul,Units.val_mul] using K.mul_mem hx hy
    inv_mem' := by
      intro x hx
      change (line x : ℂ)∈K at hx
      change (line x⁻¹ : ℂ)∈K
      simpa only [map_inv,Units.val_inv_eq_inv_val] using K.inv_mem hx }
  have hcf : c∈fixedValues := hBK (mem_cyclotomicField_of_pow_eq_one hc.pow_eq_one)
  have huf : u∈fixedValues := hpK (mem_cyclotomicField_of_pow_eq_one hu.pow_eq_one)
  have hdf : d2∈fixedValues := hBK (mem_cyclotomicField_of_pow_eq_one hd)
  have hall : (⊤ : Subgroup M) ≤ fixedValues := by
    rw [←hgen]
    exact sup_le (sup_le (Subgroup.zpowers_le.mpr hcf) (Subgroup.zpowers_le.mpr huf))
      (Subgroup.zpowers_le.mpr hdf)
  apply le_antisymm _ hKL
  apply characterField_le_iff.mpr
  intro x
  exact hall (show x∈(⊤ : Subgroup M) from trivial)

#check original_normal_field
end Feit.E7MixedOriginalNormalFieldR49
