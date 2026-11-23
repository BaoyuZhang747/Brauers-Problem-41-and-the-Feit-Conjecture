import Feit.CarterStableWallSquareR15
import Feit.VirtualDeterminant

/-! Derive the original raw reverse from the three fixed-base rank-one facts.
The original all-base geometry and longest data are only restricted to b.
No inhabitant of an old-fact signature, Gamma covariance or gallery law is added.
The operator order is inverse-after-forward on the original J carrier. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOffGammaRawReverseR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

theorem sum_pairings {H : Type*} [Group H] [Finite H] (χ ψ : Irr H) (hne : χ ≠ ψ) :
    characterInnerProduct (χ : H → ℂ) (fun x => χ x + ψ x) = 1 ∧
      characterInnerProduct (ψ : H → ℂ) (fun x => χ x + ψ x) = 1 := by
  have hχ := VirtualCharacter.coefficient_eq_pairing
    (Finsupp.single χ 1 + Finsupp.single ψ 1) χ
  have hψ := VirtualCharacter.coefficient_eq_pairing
    (Finsupp.single χ 1 + Finsupp.single ψ 1) ψ
  constructor
  · simpa [VirtualCharacter.character_add, VirtualCharacter.character_single,
      hne, Ne.symm hne, Pi.add_def] using hχ
  · simpa [VirtualCharacter.character_add, VirtualCharacter.character_single,
      hne, Ne.symm hne, Pi.add_def] using hψ

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem standardGeometry (hgeo : LeviGeometry C) : StandardLeviSplits C :=
  ⟨hgeo.full b, hgeo.local_split b, hgeo.local_le b⟩

def standardLongest (longest : SubsystemLongestChoices C) : StandardLongestChoices C where
  value := longest.value b
  in_subgroup := longest.in_subgroup b
  reverses := longest.reverses b

theorem standardInflated_eq (hgeo : LeviGeometry C) (J : Finset I)
    (hJ : J ⊆ b.support) {d : ℕ}
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    standardInflated C (standardGeometry C hgeo) J hJ ρ =
      inflated C hgeo J hJ ρ := rfl

theorem standardInducedSpace_eq (hgeo : LeviGeometry C) (J : Finset I)
    (hJ : J ⊆ b.support) {d : ℕ}
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    standardInducedSpace C (standardGeometry C hgeo) J hJ ρ =
      inducedSpace C hgeo J hJ ρ :=
  congrArg (Representation.coindV (C.parabolic b J).subtype)
    (standardInflated_eq C hgeo J hJ ρ)

theorem raw_reverse_apply (hgeo : LeviGeometry C) (J K : Finset I)
    (hJ : J ⊆ b.support) {d : ℕ}
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) (w : D.W)
    (hrev : RawReverseAt C (standardGeometry C hgeo) J K hJ ρ w)
    (f : inducedSpace C hgeo J hJ ρ) :
    RadicalAverageTranslationR14.theta (K := ℂ) (C.radical b J) (C.representative w)⁻¹
      (RadicalAverageTranslationR14.theta (K := ℂ) (C.radical b K) (C.representative w) f.val) =
      (Nat.card (C.inversionU w) : ℂ)⁻¹ • f.val := by
  have hf : f.val ∈ standardInducedSpace C (standardGeometry C hgeo) J hJ ρ := by
    rw [standardInducedSpace_eq C hgeo J hJ ρ]
    exact f.property
  exact hrev ⟨f.val, hf⟩

theorem equal_degrees_of_not_mem (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) (J : Finset I) (a : I)
    (hK : insert a J ⊆ b.support) {d : ℕ}
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) (haJ : a ∉ J)
    (hoff : a ∉ Gamma C hgeo longest J ρ)
    (hsq : wall C longest b J a ^ 2 = 1)
    (hpair : pairStabilizes C J ρ (wall C longest b J a))
    (htwo : ExactlyTwo C (standardGeometry C hgeo) J a hK ρ) :
    ExactlyTwoEqualDegrees C (standardGeometry C hgeo) J a hK ρ := by
  obtain ⟨χ, ψ, hne, hsum⟩ := htwo
  have hp := sum_pairings χ ψ hne
  have hχ : characterInnerProduct (χ : C.levi (insert a J) → ℂ)
      (rankOneCharacter C hgeo b J a hK ρ) ≠ 0 := by
    change characterInnerProduct (χ : C.levi (insert a J) → ℂ)
      (standardRankOneCharacter C (standardGeometry C hgeo) J a hK ρ) ≠ 0
    rw [hsum, hp.1]
    exact one_ne_zero
  have hψ : characterInnerProduct (ψ : C.levi (insert a J) → ℂ)
      (rankOneCharacter C hgeo b J a hK ρ) ≠ 0 := by
    change characterInnerProduct (ψ : C.levi (insert a J) → ℂ)
      (standardRankOneCharacter C (standardGeometry C hgeo) J a hK ρ) ≠ 0
    rw [hsum, hp.2]
    exact one_ne_zero
  have hdegree : χ.degree = ψ.degree := by
    by_contra hdegree
    exact hoff ⟨haJ, b, hK, hsq, hpair, χ, ψ, hne, hχ, hψ, hdegree⟩
  exact ⟨χ, ψ, hne, hdegree, hsum⟩

theorem raw_off_gamma_reverse (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest)) :
    RawOffGammaReverse C hgeo longest := by
  intro J K hJ hK a ha haJ d ρ hirr hcusp hoff
  dsimp only
  intro hmap
  by_cases hpair : pairStabilizes C J ρ (wall C longest b J a)
  · have hKJ : K = J := hmap.symm.trans hpair.1
    have hadm : insert a J ⊆ b.support := Finset.insert_subset_iff.mpr ⟨ha, hJ⟩
    have hsq := CarterStableWallSquareR15.square_eq_one C
      (standardLongest C longest) J hJ a ha haJ hpair.1
    have htwo' := htwo J a ha haJ hadm d ρ hirr hcusp hpair
    have hdegrees := equal_degrees_of_not_mem C hgeo longest J a hadm ρ
      haJ hoff hsq hpair htwo'
    have hrev : RawReverseAt C (standardGeometry C hgeo) J J hJ ρ
        (standardWall C (standardLongest C longest) J a) :=
      hequal J hJ a ha haJ hadm d ρ hirr hcusp hsq hpair hdegrees
    rw [hKJ]
    exact raw_reverse_apply C hgeo J J hJ ρ (wall C longest b J a) hrev
  · have hrev : RawReverseAt C (standardGeometry C hgeo) J K hJ ρ
        (standardWall C (standardLongest C longest) J a) :=
      hunramified J K hJ hK a ha haJ d ρ hirr hcusp hmap hpair
    exact raw_reverse_apply C hgeo J K hJ ρ (wall C longest b J a) hrev

end Feit.CarterOffGammaRawReverseR15
