import Feit.RootBaseSpanSignsR15
import Feit.CarterAdmissibleRelativeRootR15
import Feit.CarterRelativeActionR14

/-! Positivity in the literal quotient recovers the sign of every ambient
root with that image. No injectivity of projection on Gamma is required:
the nonzero image and the original simple-root coefficients suffice. -/
noncomputable section
namespace Feit.CarterRelativePositiveSignsR15
open CarterSplitRootCarrierR14 CarterRelativeActionR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem isPos_iff_of_relativeRoot_eq (J : Finset I) (hJ : J ⊆ b.support)
    (a c : I) (ha : relativeRoot C J a ≠ 0)
    (he : relativeRoot C J c = relativeRoot C J a) : b.IsPos c ↔ b.IsPos a := by
  have hout : P.root a ∉ C.rootSpan J := by
    intro hm
    exact ha ((Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mpr hm)
  have hrel : P.root c - (1 : ℚ) • P.root a ∈ C.rootSpan J := by
    rw [one_smul]
    apply (Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mp
    change (C.rootSpan J).mkQ (P.root c - P.root a) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr he
  exact RootBaseSpanSignsR15.isPos_iff_of_positive_proportional b J hJ a c 1
    (by norm_num) hout hrel

variable (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d e : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (tau : Representation ℂ (C.levi J) (Fin e → ℂ))

include hJ in
theorem isPos_of_mem_positiveRelativeGamma (a : I)
    (ha : relativeRoot C J a ∈ positiveRelativeGamma C hgeo longest J rho) :
    b.IsPos a := by
  obtain ⟨z, hz, hza⟩ := ha
  exact (isPos_iff_of_relativeRoot_eq C J hJ z a
    (CarterAdmissibleRelativeRootR15.gamma_relativeRoot_ne_zero
      C hgeo longest J rho z hz.1) hza.symm).mpr hz.2

include hJ in
theorem positive_iff (a : I) (ha : a ∈ Gamma C hgeo longest J rho) :
    relativeRoot C J a ∈ positiveRelativeGamma C hgeo longest J rho ↔ b.IsPos a :=
  ⟨isPos_of_mem_positiveRelativeGamma C hgeo longest J hJ rho a,
    fun hp => ⟨a, ⟨ha, hp⟩, rfl⟩⟩

include hJ in
theorem ambient_positive (w : D.W) (hw : C.imageSimple w J = J)
    (hpositive : Set.MapsTo (relativeEquiv C J w hw)
      (positiveRelativeGamma C hgeo longest J rho)
      (positiveRelativeGamma C hgeo longest J tau))
    (a : I) (ha : a ∈ Gamma C hgeo longest J rho) (hp : b.IsPos a) :
    b.IsPos (C.act w a) := by
  have hm := hpositive (show relativeRoot C J a ∈
    positiveRelativeGamma C hgeo longest J rho from ⟨a, ⟨ha, hp⟩, rfl⟩)
  rw [relativeEquiv_root] at hm
  exact isPos_of_mem_positiveRelativeGamma C hgeo longest J hJ tau (C.act w a) hm

include hJ in
theorem inverted_root_not_mem (w : D.W) (hw : C.imageSimple w J = J)
    (hpositive : Set.MapsTo (relativeEquiv C J w hw)
      (positiveRelativeGamma C hgeo longest J rho)
      (positiveRelativeGamma C hgeo longest J tau))
    (a : I) (hp : b.IsPos a) (hn : ¬ b.IsPos (C.act w a)) :
    a ∉ Gamma C hgeo longest J rho := by
  intro ha
  exact hn (ambient_positive C hgeo longest J hJ rho tau w hw hpositive a ha hp)

end Feit.CarterRelativePositiveSignsR15
