import Feit.E6AmbientCommutantR44
import Feit.HeckeTwoCellScalarR16

/-! E6 Step 2 uses two distinct members of the original full Carter basis.
Their injective action on K[G]e gives the required two-cell independence.
The normalized generator and identity basis indices remain explicit source
identifications; no independence is required on a selected simple component. -/
noncomputable section
namespace Feit.E6CarterAmbientIndependenceR44
open Representation

variable {K G V J : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] (rho : Representation K G V)
  (carter : Module.Basis J K (IntertwiningMap rho rho))

theorem full_basis_two_cell (j identityIndex : J) (hne : j ≠ identityIndex)
    (c : Kˣ) (T : Module.End K V)
    (hT : T = (c : K) • (carter j).toLinearMap)
    (hidentity : (carter identityIndex).toLinearMap = 1) :
    LinearIndependent K ![T, (1 : Module.End K V)] := by
  have hb : LinearIndependent K (fun k => (carter k).toLinearMap) :=
    carter.linearIndependent.map'
      (IntertwiningMap.toLinearMapl (ρ := rho) (σ := rho))
      (LinearMap.ker_eq_bot.mpr (IntertwiningMap.toLinearMap_injective rho rho))
  have hpair : LinearIndependent K
      ![(carter j).toLinearMap, (carter identityIndex).toLinearMap] :=
    LinearIndependent.pair_iff.mpr
      ((LinearIndepOn.pair_iff _ hne).mp (hb.linearIndepOn {j, identityIndex}))
  have hscaled : LinearIndependent K
      ![(c : K) • (carter j).toLinearMap, (1 : K) • (carter identityIndex).toLinearMap] :=
    (LinearIndependent.pair_smul_smul_iff c.isUnit isUnit_one).mpr hpair
  simpa only [one_smul, ← hT, hidentity] using hscaled

end Feit.E6CarterAmbientIndependenceR44
