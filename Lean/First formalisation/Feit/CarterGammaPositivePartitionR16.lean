import Feit.RootBaseOppositeSignsR16
import Feit.CarterGammaReflectionClosureR16
import Feit.CarterRelativePositiveSignsR15

/-! The original ambient positive system gives a genuine positive/negative
partition of the literal relative Gamma. No injectivity or normalized
relative root-system identification is used. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaPositivePartitionR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem isPos_iff_of_relativeRoot_neg (J : Finset I) (hJ : J ⊆ b.support)
    (a c : I) (ha : relativeRoot C J a ≠ 0)
    (he : relativeRoot C J c = -relativeRoot C J a) : b.IsPos c ↔ ¬ b.IsPos a := by
  have hout : P.root a ∉ C.rootSpan J := by
    intro hm
    exact ha ((Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mpr hm)
  have hrel : P.root c - (-1 : ℚ) • P.root a ∈ C.rootSpan J := by
    apply (Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mp
    change (C.rootSpan J).mkQ (P.root c - (-1 : ℚ) • P.root a) = 0
    rw [map_sub, map_smul, neg_one_smul]
    exact sub_eq_zero.mpr he
  exact RootBaseOppositeSignsR16.isPos_iff_not_of_negative_proportional
    b J hJ a c (-1) (by norm_num) hout hrel

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hBN hroot hJ in
theorem neg_mem_positive_iff (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) :
    -q ∈ positiveRelativeGamma C hgeo longest J rho ↔
      q ∉ positiveRelativeGamma C hgeo longest J rho := by
  obtain ⟨a, ha, rfl⟩ := hq
  obtain ⟨c, hc, he⟩ := CarterGammaReflectionClosureR16.neg_mem
    C hBN hroot hgeo longest J rho _ (show relativeRoot C J a ∈
      relativeGamma C hgeo longest J rho from ⟨a, ha, rfl⟩)
  rw [← he, CarterRelativePositiveSignsR15.positive_iff C hgeo longest J hJ rho c hc,
    CarterRelativePositiveSignsR15.positive_iff C hgeo longest J hJ rho a ha]
  exact isPos_iff_of_relativeRoot_neg C J hJ a c
    (CarterAdmissibleRelativeRootR15.gamma_relativeRoot_ne_zero C hgeo longest J rho a ha) he

include hBN hroot hJ in
theorem positive_or_negative (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) :
    q ∈ positiveRelativeGamma C hgeo longest J rho ∨
      -q ∈ positiveRelativeGamma C hgeo longest J rho := by
  by_cases hp : q ∈ positiveRelativeGamma C hgeo longest J rho
  · exact Or.inl hp
  · exact Or.inr ((neg_mem_positive_iff C hBN hroot hgeo longest J hJ rho q hq).mpr hp)

include hBN hroot hJ in
theorem not_both_positive (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) :
    ¬ (q ∈ positiveRelativeGamma C hgeo longest J rho ∧
      -q ∈ positiveRelativeGamma C hgeo longest J rho) := by
  rintro ⟨hp, hn⟩
  exact ((neg_mem_positive_iff C hBN hroot hgeo longest J hJ rho q hq).mp hn) hp

end Feit.CarterGammaPositivePartitionR16
