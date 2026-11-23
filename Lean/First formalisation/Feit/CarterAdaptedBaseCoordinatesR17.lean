import Feit.CarterAllBaseLongestConjugationR15
import Feit.CarterBaseTransportLawsR15

/-! An explicit base agreeing with the original Gamma signs gives an actual
Weyl transporter to an original-base standard wall. Existence of such a base
for every Gamma-simple ray is deliberately a separate geometric obligation. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAdaptedBaseCoordinatesR17
open CarterSplitRootCarrierR14 CarterTransportedBaseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_standard_coordinates (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) (base : P.Base)
    (J : Finset I) (hJ : J ⊆ base.support) (alpha : I)
    (halpha : alpha ∈ base.support) (haJ : alpha ∉ J) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hsign : ∀ i ∈ Gamma C hgeo longest J rho, base.IsPos i ↔ b.IsPos i) :
    ∃ w : D.W,
      movedBase C w base = b ∧
      C.imageSimple w J ⊆ b.support ∧
      C.act w alpha ∈ b.support ∧
      C.act w alpha ∉ C.imageSimple w J ∧
      wall C longest b (C.imageSimple w J) (C.act w alpha) =
        w * wall C longest base J alpha * w⁻¹ ∧
      ∀ i ∈ Gamma C hgeo longest J rho, b.IsPos (C.act w i) ↔ b.IsPos i := by
  obtain ⟨v, hv⟩ := CarterBaseTransitivityR15.exists_movedBase C base
  have hbase : movedBase C v⁻¹ base = b := by
    rw [← hv]
    exact CarterBaseTransportLawsR15.movedBase_inv C v b
  have hsub : C.imageSimple v⁻¹ J ⊆ b.support := by
    have h := CarterMovingParabolicR15.imageSimple_subset C v⁻¹ base J hJ
    simpa only [hbase] using h
  have hsimple : C.act v⁻¹ alpha ∈ b.support := by
    have h : C.act v⁻¹ alpha ∈ (movedBase C v⁻¹ base).support := by
      rw [movedBase_support]
      exact Finset.mem_map.mpr ⟨alpha, halpha, rfl⟩
    simpa only [hbase] using h
  have hout : C.act v⁻¹ alpha ∉ C.imageSimple v⁻¹ J := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp hmem
    have hia : i = alpha := (C.act v⁻¹).injective heq
    exact haJ (hia ▸ hi)
  have hwall := CarterAllBaseLongestConjugationR15.wall_conjugate
    C longest base v⁻¹ J alpha (Finset.insert_subset_iff.mpr ⟨halpha, hJ⟩)
  rw [hbase] at hwall
  refine ⟨v⁻¹, hbase, hsub, hsimple, hout, hwall, ?_⟩
  intro i hi
  have hp := movedBase_isPos C v⁻¹ base i
  rw [hbase] at hp
  exact hp.trans (hsign i hi)

end Feit.CarterAdaptedBaseCoordinatesR17
