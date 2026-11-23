import Feit.SimpleRepresentationClasses
import Feit.ModularRestrictionCoefficient

/-! The actual restriction coefficient formula over the constructed finite
set of all simple classes. Neither class coverage nor distinctness is an input. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open CompositionMultiplicity RepresentationRestrictionScalars

universe u
variable {K G V M : Type u} [Field K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (N : Subgroup G) (ρ : Representation K N V) (τ : Representation K G M)

local instance : IsNoetherian (MonoidAlgebra K G) τ.asModule :=
  isNoetherian_of_tower K inferInstance
local instance : IsArtinian (MonoidAlgebra K G) τ.asModule :=
  isArtinian_of_tower K inferInstance

def compositionWeight (c : Class K G) : ℕ :=
  multiplicity (R := MonoidAlgebra K G) (Carrier K G c) τ.asModule

/-- Literal restriction of actual Jordan–Hölder coefficients. -/
theorem restriction_coefficient_eq_sum :
    ModularCoefficientHom.coefficient N ρ τ = ∑ c : Class K G,
      compositionWeight τ c * ModularCoefficientHom.coefficient N ρ (representation K G c) := by
  classical
  let s := chosenSeries (R := MonoidAlgebra K G) (Restricted N τ)
  have hcover : ∀ i : Fin s.length, ∃ c : Class K G,
      Nonempty (Restricted N (representation K G c) ≃ₗ[MonoidAlgebra K G]
        compositionFactor s i) := by
    intro i
    let : IsSimpleModule (MonoidAlgebra K G) (compositionFactor s i) :=
      compositionFactor_isSimple s i
    obtain ⟨c, ⟨e⟩⟩ := RegularSimpleClasses.exists_carrier_equiv
      (MonoidAlgebra K G) (compositionFactor s i)
    exact ⟨c, ⟨(ambientEquiv N (representation K G c)).trans
      ((GroupAlgebraRepresentation.moduleEquiv (K := K) (G := G)).trans e.symm)⟩⟩
  have hdistinct : ∀ c d : Class K G,
      Nonempty (Restricted N (representation K G c) ≃ₗ[MonoidAlgebra K G]
        Restricted N (representation K G d)) → c = d := by
    rintro c d ⟨e⟩
    apply (class_eq_iff K G c d).mpr
    exact ⟨equivOfModuleEquiv ((ambientEquiv N (representation K G c)).symm.trans
      (e.trans (ambientEquiv N (representation K G d))))⟩
  have h := ModularRestrictionCoefficient.restriction_coefficient_formula N ρ τ
    (fun c : ULift.{u} (Class K G) => Carrier K G c.down)
    (fun c : ULift.{u} (Class K G) => representation K G c.down) s
    (chosenSeries_head _) (chosenSeries_last _)
    (fun i => by obtain ⟨c, hc⟩ := hcover i; exact ⟨⟨c⟩, hc⟩)
    (fun c d e => ULift.ext _ _ (hdistinct c.down d.down e))
  have hsum : (∑ c : ULift.{u} (Class K G),
      multiplicity (R := MonoidAlgebra K G) (Restricted N (representation K G c.down))
        (Restricted N τ) *
        ModularCoefficientHom.coefficient N ρ (representation K G c.down)) =
      ∑ c : Class K G,
        multiplicity (R := MonoidAlgebra K G) (Restricted N (representation K G c))
          (Restricted N τ) *
          ModularCoefficientHom.coefficient N ρ (representation K G c) :=
    Fintype.sum_equiv _root_.Equiv.ulift _ _ (fun _ => rfl)
  change ModularCoefficientHom.coefficient N ρ τ =
    ∑ c : ULift.{u} (Class K G),
      multiplicity (R := MonoidAlgebra K G) (Restricted N (representation K G c.down))
        (Restricted N τ) * ModularCoefficientHom.coefficient N ρ (representation K G c.down) at h
  rw [hsum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  change multiplicity (R := MonoidAlgebra K G) (Carrier K G c) τ.asModule =
    multiplicity (R := MonoidAlgebra K G)
      (Restricted N (representation K G c)) (Restricted N τ)
  rw [multiplicity_equiv (Restricted N (representation K G c)) (ambientEquiv N τ)]
  unfold CompositionMultiplicity.multiplicity seriesMultiplicity
  apply Finset.sum_congr rfl
  intro i _
  unfold indicator
  congr 1
  apply propext
  constructor
  · rintro ⟨e⟩
    exact ⟨((ambientEquiv N (representation K G c)).trans
      (GroupAlgebraRepresentation.moduleEquiv (K := K) (G := G))).trans e⟩
  · rintro ⟨e⟩
    exact ⟨((GroupAlgebraRepresentation.moduleEquiv (K := K) (G := G)).symm.trans
      (ambientEquiv N (representation K G c)).symm).trans e⟩

end Feit.SimpleRepresentationClasses
