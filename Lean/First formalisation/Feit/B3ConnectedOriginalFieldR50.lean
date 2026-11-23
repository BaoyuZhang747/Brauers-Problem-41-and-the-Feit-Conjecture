import Feit.B3LinearOriginalFieldOperatorsR49

/-! The original connected-family inducing line has the SAME coinduced
carrier and ordinary field operator as the retained rational-line construction.
Its full Carter basis consists of literal normalized fixed-representative
averages. Spanning derives commutation with every intertwiner, supplying
the rational primitive-range upper construction. The basis and its actual
average formulas are precise HL/Bruhat applications; commutation is not an
input. No new coinduction or Hecke theory is reconstructed. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalFieldR50
open Representation B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalFieldOperatorsR49
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalAverageTranslationR14 (theta)

variable {G W : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ)=(c : ℂ))
  (K : IntermediateField ℚ ℂ) (phi : MulAut G)
  (hB : B.map phi.toMonoidHom=B)
  (hline : ∀ b : B, beta (subgroupEquiv phi B B hB b)=beta b)

local instance fieldAdd : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))

local instance fieldEndModule : Module K (Module.End K (fieldSpace B beta hbeta K)) :=
  LinearMap.module (S := K) (R := K) (R₂ := K)
    (M := fieldSpace B beta hbeta K) (M₂ := fieldSpace B beta hbeta K)
    (σ₁₂ := RingHom.id K)
local instance fieldEndSMul : SMul K (Module.End K (fieldSpace B beta hbeta K)) :=
  (fieldEndModule B beta hbeta K).toSMul

variable
  (basis : Module.Basis W K (IntertwiningMap
    (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)))
  (U : W → Subgroup G) (representative : W → G) (scale : W → K)
  (hU : ∀ w, (U w).map phi.toMonoidHom=U w)
  (hfixed : ∀ w, phi (representative w)=representative w)
  (hoperator : ∀ w (f : fieldSpace B beta hbeta K),
    ((basis w) f).val=scale w • theta (K := K) (U w) (representative w) f.val)

include hU hfixed hoperator in
theorem original_full_commutant
    (u : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)) :
    Commute (fieldUnit B beta hbeta K phi hB hline).val u.toLinearMap := by
  let forget : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)
      →ₗ[K] Module.End K (fieldSpace B beta hbeta K) :=
    IntertwiningMap.toLinearMapl _ _
  let left := (LinearMap.mulLeft K (fieldUnit B beta hbeta K phi hB hline).val).comp forget
  let right := (LinearMap.mulRight K (fieldUnit B beta hbeta K phi hB hline).val).comp forget
  have heq : left=right := by
    apply basis.ext
    intro w
    change (fieldUnit B beta hbeta K phi hB hline).val*(basis w).toLinearMap=
      (basis w).toLinearMap*(fieldUnit B beta hbeta K phi hB hline).val
    exact (original_average_commutes B beta hbeta K phi hB hline (basis w)
      (U w) (representative w) (scale w) (hoperator w) (hU w) (hfixed w)).eq
  exact LinearMap.congr_fun heq u

set_option pp.maxSteps 20000 in
#check original_full_commutant
end Feit.B3ConnectedOriginalFieldR50
