import Feit.CarterRelativeActionR14

/-! Recover ambient positivity from the literal relative-root image.
Projection injectivity and moving Gamma covariance remain explicit geometric
obligations. Neither is hidden in a supplied positive-system dictionary. -/
noncomputable section
namespace Feit.CarterRelativePositivityR14
open CarterSplitRootCarrierR14 CarterRelativeActionR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C) (J : Finset I)
  {d : ℕ} (ρ τ : Representation ℂ (C.levi J) (Fin d → ℂ))

theorem positive_iff
    (hinj : Set.InjOn (relativeRoot C J) (Gamma C hgeo longest J ρ))
    (a : I) (ha : a ∈ Gamma C hgeo longest J ρ) :
    relativeRoot C J a ∈ positiveRelativeGamma C hgeo longest J ρ ↔ b.IsPos a := by
  constructor
  · rintro ⟨z, hz, hza⟩
    have he : z = a := hinj hz.1 ha hza
    exact he ▸ hz.2
  · intro hp
    exact ⟨a, ⟨ha, hp⟩, rfl⟩

theorem relativeGamma_mapsTo (w : D.W) (hw : C.imageSimple w J = J)
    (hGamma : Set.MapsTo (C.act w) (Gamma C hgeo longest J ρ)
      (Gamma C hgeo longest J τ)) :
    Set.MapsTo (relativeEquiv C J w hw) (relativeGamma C hgeo longest J ρ)
      (relativeGamma C hgeo longest J τ) := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨C.act w a, hGamma ha, (relativeEquiv_root C J w hw a).symm⟩

theorem ambient_positive (w : D.W) (hw : C.imageSimple w J = J)
    (hinj : Set.InjOn (relativeRoot C J) (Gamma C hgeo longest J τ))
    (hGamma : Set.MapsTo (C.act w) (Gamma C hgeo longest J ρ)
      (Gamma C hgeo longest J τ))
    (hpositive : Set.MapsTo (relativeEquiv C J w hw)
      (positiveRelativeGamma C hgeo longest J ρ)
      (positiveRelativeGamma C hgeo longest J τ))
    (a : I) (ha : a ∈ Gamma C hgeo longest J ρ) (hp : b.IsPos a) :
    b.IsPos (C.act w a) := by
  have hm : relativeRoot C J a ∈ positiveRelativeGamma C hgeo longest J ρ :=
    ⟨a, ⟨ha, hp⟩, rfl⟩
  have hout := hpositive hm
  rw [relativeEquiv_root] at hout
  exact (positive_iff C hgeo longest J τ hinj (C.act w a) (hGamma ha)).mp hout

theorem inverted_root_not_mem (w : D.W) (hw : C.imageSimple w J = J)
    (hinj : Set.InjOn (relativeRoot C J) (Gamma C hgeo longest J τ))
    (hGamma : Set.MapsTo (C.act w) (Gamma C hgeo longest J ρ)
      (Gamma C hgeo longest J τ))
    (hpositive : Set.MapsTo (relativeEquiv C J w hw)
      (positiveRelativeGamma C hgeo longest J ρ)
      (positiveRelativeGamma C hgeo longest J τ))
    (a : I) (hp : b.IsPos a) (hn : ¬ b.IsPos (C.act w a)) :
    a ∉ Gamma C hgeo longest J ρ := by
  intro ha
  exact hn (ambient_positive C hgeo longest J ρ τ w hw hinj hGamma hpositive a ha hp)

end Feit.CarterRelativePositivityR14
