import Feit.B3ConnectedOriginalHeckeDescentR50
import Feit.B3LinearOriginalFieldOperatorsR49

/-! Commutation with the three original simple normalized averages extends
to the whole original commutant via the actual coefficient Hecke equivalence.
The final original application uses the derived originalHeckeEquiv and its
generator formula; this intermediate helper does not declare them as source
outcomes. No sixteen-word normalization is required by this shorter route. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalHeckeFieldR50
open Representation B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalFieldOperatorsR49 CoxeterHeckePresentationR2
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalAverageTranslationR14 (theta)

variable {G I : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ)=(c : ℂ))
  (K : IntermediateField ℚ ℂ) (phi : MulAut G)
  (hB : B.map phi.toMonoidHom=B)
  (hline : ∀ b : B, beta (subgroupEquiv phi B B hB b)=beta b)

local instance fieldAdd : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))

variable (M : CoxeterMatrix I) (param : I → K)
  (Psi : CoxeterHeckePresentationR2.Algebra K M param ≃ₐ[K]
    IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (TK : I → IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (hgen : ∀ i, Psi (generator K M param i)=TK i)
  (U : I → Subgroup G) (representative : I → G) (scale : I → K)
  (hU : ∀ i, (U i).map phi.toMonoidHom=U i)
  (hfixed : ∀ i, phi (representative i)=representative i)
  (hoperator : ∀ i (f : fieldSpace B beta hbeta K),
    (TK i f).val=scale i • theta (K := K) (U i) (representative i) f.val)

include Psi hgen hU hfixed hoperator in
theorem original_full_commutant
    (u : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)) :
    Commute (fieldUnit B beta hbeta K phi hB hline).val u.toLinearMap := by
  have hall : ∀ x : CoxeterHeckePresentationR2.Algebra K M param,
      Commute (fieldUnit B beta hbeta K phi hB hline).val (Psi x).toLinearMap := by
    intro x
    apply generator_induction K M param
      (P := fun x => Commute (fieldUnit B beta hbeta K phi hB hline).val
        (Psi x).toLinearMap) ?_ ?_ ?_ ?_ x
    · intro c
      rw [Psi.commutes]
      change (fieldUnit B beta hbeta K phi hB hline).val *
          (algebraMap K (Module.End K (fieldSpace B beta hbeta K)) c)=
        (algebraMap K (Module.End K (fieldSpace B beta hbeta K)) c) *
          (fieldUnit B beta hbeta K phi hB hline).val
      apply LinearMap.ext
      intro f
      exact (fieldUnit B beta hbeta K phi hB hline).val.map_smul c f
    · intro i
      rw [hgen]
      exact original_average_commutes B beta hbeta K phi hB hline (TK i)
        (U i) (representative i) (scale i) (hoperator i) (hU i) (hfixed i)
    · intro x y hx hy
      rw [map_add]
      exact hx.add_right hy
    · intro x y hx hy
      rw [map_mul]
      exact hx.mul_right hy
  obtain ⟨x,rfl⟩ := Psi.surjective u
  exact hall x

set_option pp.maxSteps 20000 in
#check original_full_commutant
end Feit.B3ConnectedOriginalHeckeFieldR50
