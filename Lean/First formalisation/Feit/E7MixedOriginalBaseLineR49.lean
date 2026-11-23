import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Construct the ordinary line on the SAME B=L*Tdelta from its literal
three cyclic factors and the prescribed root values. The direct-product
dictionary and generator orders are original group data, not a supplied
character or extension. This is the B-line used by the mixed E7 proof. -/
noncomputable section
namespace Feit.E7MixedOriginalBaseLineR49

theorem exists_original_base_line
    {B C U T K : Type*} [Group B] [Group C] [Group U] [Group T] [CommGroup K]
    (e : B ≃* C × (U × T)) (c u delta : B) (c0 : C) (u0 : U) (d0 : T)
    (hc : e c=(c0,1,1)) (hu : e u=(1,u0,1)) (hd : e delta=(1,1,d0))
    (hcgen : ∀ x : C, x∈Subgroup.zpowers c0)
    (hugen : ∀ x : U, x∈Subgroup.zpowers u0)
    (hdgen : ∀ x : T, x∈Subgroup.zpowers d0)
    (zeta xi eta : K)
    (hzc : zeta^orderOf c0=1) (hxu : xi^orderOf u0=1) (hed : eta^orderOf d0=1) :
    ∃ beta : B →* K,
      beta c=zeta ∧ beta u=xi ∧ beta delta=eta ∧
      ∀ r t v : ℕ, beta (c^r*u^t*delta^v)=zeta^r*xi^t*eta^v := by
  let bc : C →* K := monoidHomOfForallMemZpowers hcgen
    (orderOf_dvd_iff_pow_eq_one.mpr hzc)
  let bu : U →* K := monoidHomOfForallMemZpowers hugen
    (orderOf_dvd_iff_pow_eq_one.mpr hxu)
  let bd : T →* K := monoidHomOfForallMemZpowers hdgen
    (orderOf_dvd_iff_pow_eq_one.mpr hed)
  have hbc : bc c0=zeta := monoidHomOfForallMemZpowers_apply_gen _ _
  have hbu : bu u0=xi := monoidHomOfForallMemZpowers_apply_gen _ _
  have hbd : bd d0=eta := monoidHomOfForallMemZpowers_apply_gen _ _
  let beta : B →* K := (bc.coprod (bu.coprod bd)).comp e.toMonoidHom
  have hbetac : beta c=zeta := by simp [beta,hc,hbc]
  have hbetau : beta u=xi := by simp [beta,hu,hbu]
  have hbetad : beta delta=eta := by simp [beta,hd,hbd]
  refine ⟨beta,hbetac,hbetau,hbetad,?_⟩
  intro r t v
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,hbetac,hbetau,hbetad]

#check exists_original_base_line
end Feit.E7MixedOriginalBaseLineR49
