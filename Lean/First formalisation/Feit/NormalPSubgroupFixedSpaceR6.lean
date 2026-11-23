import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.GroupTheory.PGroup

/-! A faithful irreducible natural linear action in defining characteristic
has no nontrivial normal p-subgroup. The nonzero fixed vector is supplied by
the proved finite p-group action theorem; normality proves fixed-space
invariance. Concrete group consumers must prove irreducibility themselves. -/

noncomputable section
namespace Feit.NormalPSubgroupFixedSpaceR6

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
  (ρ : G →* LinearMap.GeneralLinearGroup K V)

def fixedSubmodule (P : Subgroup G) : Submodule K V where
  carrier := {v | ∀g, g∈P → ρ g • v=v}
  zero_mem' := by intro g _; exact smul_zero _
  add_mem' hv hw := by
    intro g hg
    rw [smul_add,hv g hg,hw g hg]
  smul_mem' c v hv := by
    intro g hg
    change (ρ g).val (c • v)=c • v
    rw [map_smul]
    exact congrArg (c • ·) (hv g hg)

theorem fixedSubmodule_invariant (P : Subgroup G) [P.Normal] (g : G)
    (v : V) (hv : v∈fixedSubmodule ρ P) : ρ g • v∈fixedSubmodule ρ P := by
  intro a ha
  have hc : g⁻¹*a*g∈P := by
    simpa using (inferInstance : P.Normal).conj_mem a ha g⁻¹
  have hf := hv (g⁻¹*a*g) hc
  have he := congrArg (fun w : V => ρ g • w) hf
  simpa [map_mul,map_inv,mul_smul] using he

variable [Finite V] (p : ℕ) [Fact p.Prime]

theorem normal_p_subgroup_eq_bot (hρ : Function.Injective ρ)
    (hirr : ∀W : Submodule K V,
      (∀g : G,∀v∈W,ρ g • v∈W) → W≠⊥ → W=⊤)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (hp : p ∣ Nat.card V) : P=⊥ := by
  letI : MulAction G V := MulAction.compHom V ρ
  have hz : (0:V)∈MulAction.fixedPoints P V := by
    intro g
    change ρ g.val • (0:V)=0
    exact smul_zero _
  obtain ⟨v,hv,hv0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hp hz
  have hv' : v∈fixedSubmodule ρ P := fun g hg => hv ⟨g,hg⟩
  have hne : fixedSubmodule ρ P≠⊥ := by
    intro he
    rw [he,Submodule.mem_bot] at hv'
    exact hv0 hv'.symm
  have htop := hirr (fixedSubmodule ρ P) (fixedSubmodule_invariant ρ P) hne
  apply (Subgroup.eq_bot_iff_forall P).mpr
  intro a ha
  apply hρ
  rw [map_one]
  apply Units.ext
  apply LinearMap.ext
  intro w
  have hw : w∈fixedSubmodule ρ P := by rw [htop]; trivial
  exact hw a ha

end Feit.NormalPSubgroupFixedSpaceR6
