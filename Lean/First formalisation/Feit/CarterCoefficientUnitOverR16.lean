import Feit.CoefficientCharacterEquivalence
import Feit.CarterPairCoefficientR15

/-! A stable original pair supplies a coefficient intertwiner over its actual
coefficient field. The existing Hom base-change equivalence constructs the
invertible map; no scalar root or power normalization is required. -/
noncomputable section
namespace Feit.CarterCoefficientUnitOverR16
open CarterCoefficientIntertwinerR15

section CoefficientField

variable {K G ι : Type*} [Field K] [Group G] [Finite G]
  [Fintype ι] [DecidableEq ι]

theorem exists_coefficient_unit (φ : K →+* ℂ) (L : Subgroup G)
    (ρ : Representation K L (ι → K))
    [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
    (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))
    (hchar : ∀ l : L, (coordinateScalarExtension φ ρ).character
      (inverseLeviAction L n hn l) = (coordinateScalarExtension φ ρ).character l) :
    ∃ S : (Module.End K (ι → K))ˣ, ∀ (l : L) (v : ι → K),
      (S : Module.End K (ι → K)) (ρ (inverseLeviAction L n hn l) v) =
        ρ l ((S : Module.End K (ι → K)) v) := by
  have hc : (coordinateScalarExtension φ ρ).character =
      (coordinateScalarExtension φ
        (ρ.comp (inverseLeviAction L n hn).toMonoidHom)).character := by
    funext l
    exact (hchar l).symm
  obtain ⟨e⟩ := coefficientEquiv_of_complex_character_eq φ ρ
    (ρ.comp (inverseLeviAction L n hn).toMonoidHom) hc
  refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e.symm.toLinearEquiv, ?_⟩
  intro l v
  exact LinearMap.congr_fun (e.symm.isIntertwining' l) v

end CoefficientField

section OriginalPair
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {K G I X Y : Type*} [Field K] [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {d : ℕ}

theorem exists_pair_coefficient_unit (φ : K →+* ℂ) (J : Finset I)
    (ρ : Representation K (C.levi J) (Fin d → K))
    [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
    (w : D.W) (hpair : pairStabilizes C J (coordinateScalarExtension φ ρ) w) :
    ∃ S : (Module.End K (Fin d → K))ˣ, ∀ (l : C.levi J) (v : Fin d → K),
      (S : Module.End K (Fin d → K))
        (ρ (inverseLeviAction (C.levi J) (C.representative w)
          (CarterPairCoefficientR15.representative_mem_normalizer
            C hBN hroot J (coordinateScalarExtension φ ρ) w hpair) l) v) =
        ρ l ((S : Module.End K (Fin d → K)) v) := by
  exact exists_coefficient_unit φ (C.levi J) ρ (C.representative w)
    (CarterPairCoefficientR15.representative_mem_normalizer
      C hBN hroot J (coordinateScalarExtension φ ρ) w hpair)
    (CarterPairCoefficientR15.character_fixed
      C hBN hroot J (coordinateScalarExtension φ ρ) w hpair)

end OriginalPair
end Feit.CarterCoefficientUnitOverR16
