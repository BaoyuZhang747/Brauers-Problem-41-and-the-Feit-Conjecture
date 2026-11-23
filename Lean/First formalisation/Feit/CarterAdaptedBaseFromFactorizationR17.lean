import Feit.CarterConjugationInversionsR17
import Feit.CarterGammaExtremeRayR17

/-! The actual conjugation factorization constructs an adapted ambient base.
The factorization is the separate descent conclusion, not an adapted-base
input. Positivity is derived on both signs of the literal Gamma. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAdaptedBaseFromFactorizationR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterTransportedBaseR15 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hBN hroot hJ hK in
theorem sign_iff_of_positive (u : D.W) (himage : C.imageSimple u J = K)
    (hpos : ∀ a ∈ Gamma C hgeo longest J rho, b.IsPos a → b.IsPos (C.act u a))
    (a : I) (ha : a ∈ Gamma C hgeo longest J rho) :
    b.IsPos (C.act u a) ↔ b.IsPos a := by
  refine ⟨?_, hpos a ha⟩
  intro hu
  by_contra hn
  obtain ⟨c, hc, he⟩ := CarterGammaReflectionClosureR16.neg_mem C hBN hroot hgeo longest
    J rho (relativeRoot C J a) (show relativeRoot C J a ∈
      relativeGamma C hgeo longest J rho from ⟨a, ha, rfl⟩)
  have hne := CarterAdmissibleRelativeRootR15.gamma_relativeRoot_ne_zero C hgeo longest J rho a ha
  have hcp := (CarterGammaPositivePartitionR16.isPos_iff_of_relativeRoot_neg
    C J hJ a c hne he).mpr hn
  have hcpos := hpos c hc hcp
  have hm := congrArg (CarterMovingRootSpanR14.movingEquiv C J u) he
  rw [map_neg, CarterMovingRootSpanR14.movingEquiv_root,
    CarterMovingRootSpanR14.movingEquiv_root, himage] at hm
  have hnew : relativeRoot C K (C.act u a) ≠ 0 := by
    intro hz
    apply hne
    apply (CarterMovingRootSpanR14.movingEquiv C J u).injective
    rw [map_zero, CarterMovingRootSpanR14.movingEquiv_root, himage, hz]
  exact ((CarterGammaPositivePartitionR16.isPos_iff_of_relativeRoot_neg
    C K hK (C.act u a) (C.act u c) hnew hm).mp hcpos) hu

include hBN hroot hJ hK in
theorem exists_adapted_base (base : P.Base) (a : I)
    (ha : a ∈ Gamma C hgeo longest J rho) (hJa : insert a J ⊆ base.support)
    (hsquare : (wall C longest base J a) ^ 2 = 1)
    (hpair : pairStabilizes C J rho (wall C longest base J a))
    (hext : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho)
      (relativeRoot C J a))
    (u v : D.W) (himage : C.imageSimple u J = K)
    (heq : wall C longest base J a = u⁻¹ * v * u)
    (hlen : C.coxeter.length (wall C longest base J a) =
      C.coxeter.length v + 2 * C.coxeter.length u)
    (hau : C.act u a ∈ b.support) :
    ∃ beta : P.Base, insert a J ⊆ beta.support ∧
      ∀ c ∈ Gamma C hgeo longest J rho, beta.IsPos c ↔ b.IsPos c := by
  have hsingle := CarterGammaExtremeRayR17.wall_inversion_pos_smul
    C hBN hroot hgeo longest J hJ rho base a ha hJa hsquare hpair hext
  have hpos := CarterConjugationInversionsR17.positive_of_single_ray_inversions
    C hgeo longest J K hK rho a ha u v (wall C longest base J a) himage heq hlen
    (b.isPos_of_mem_support hau) hsingle
  refine ⟨movedBase C u⁻¹ b, ?_, ?_⟩
  · intro i hi
    have hui : C.act u i ∈ b.support := by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hau
      · apply hK
        rw [← himage]
        exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
    rw [movedBase_support]
    refine Finset.mem_map.mpr ⟨C.act u i, hui, ?_⟩
    change C.act u⁻¹ (C.act u i) = i
    simp [RootCoordinates.act]
  · intro c hc
    have hb := movedBase_isPos C u⁻¹ b (C.act u c)
    have hcancel : C.act u⁻¹ (C.act u c) = c := by simp [RootCoordinates.act]
    rw [hcancel] at hb
    exact hb.trans (sign_iff_of_positive C hBN hroot hgeo longest J K hJ hK rho u himage hpos c hc)

end Feit.CarterAdaptedBaseFromFactorizationR17
