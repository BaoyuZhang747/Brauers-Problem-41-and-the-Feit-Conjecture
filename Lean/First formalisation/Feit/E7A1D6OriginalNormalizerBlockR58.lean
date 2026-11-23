import Feit.E7A1D6OriginalRelativeQuotientR58

/-! The SAME original D4 quotient action from the full A1 x D6 normalizer square.
The raw product action is on the full natural root space, modulo a correction
in the SAME Levi span. Its actual paired-source/normalizer interpretation is
an explicit original-model obligation. No quotient block law, selected simple
family, relative-group model or source inhabitant is supplied here. -/
noncomputable section
set_option Elab.async false
open scoped Classical
namespace Feit.E7A1D6OriginalNormalizerBlockR58
open E7OrderSixLattice E7A1D6OriginalRelativeExclusionR57
  E7A1D6OriginalRelativeQuotientR58

abbrev HSpace := ℚ × (Fin 6 → ℚ)

/-- Natural coordinates of the SAME H, with positive A1 root theta=-alpha0. -/
def hCoordinates (x : RationalSpace) : HSpace :=
  (x 0 / 2, ![x 6 - x 0 / 2, x 5 - x 6 - x 0 / 2,
    x 4 - x 5 - x 0 / 2, x 3 - x 4 - x 0 / 2,
    x 1 + x 2 - x 3 - x 0 / 2, x 2 - x 1 - x 0 / 2])

def hProjection (v : HSpace) : QuotientCoordinates :=
  (v.1, (v.2 0, v.2 1))

theorem hProjection_coordinates (x : RationalSpace) :
    hProjection (hCoordinates x) = coordinateMap x := rfl

/-- A representative aligned with the two actual H factors, before quotient. -/
def alignedSection (q : QuotientCoordinates) : RationalSpace :=
  ![2 * q.1, 2 * q.1 + (q.2.1 + q.2.2) / 2,
    3 * q.1 + (q.2.1 + q.2.2) / 2, 4 * q.1 + q.2.1 + q.2.2,
    3 * q.1 + q.2.1 + q.2.2, 2 * q.1 + q.2.1 + q.2.2,
    q.1 + q.2.1]

theorem hCoordinates_section (q : QuotientCoordinates) :
    hCoordinates (alignedSection q) =
      (q.1, ![q.2.1, q.2.2, 0, 0, 0, 0]) := by
  apply Prod.ext
  · change 2 * q.1 / 2 = q.1
    ring
  · change ![q.1 + q.2.1 - 2 * q.1 / 2,
      2 * q.1 + q.2.1 + q.2.2 - (q.1 + q.2.1) - 2 * q.1 / 2,
      3 * q.1 + q.2.1 + q.2.2 - (2 * q.1 + q.2.1 + q.2.2) - 2 * q.1 / 2,
      4 * q.1 + q.2.1 + q.2.2 - (3 * q.1 + q.2.1 + q.2.2) - 2 * q.1 / 2,
      (2 * q.1 + (q.2.1 + q.2.2) / 2) + (3 * q.1 + (q.2.1 + q.2.2) / 2) -
        (4 * q.1 + q.2.1 + q.2.2) - 2 * q.1 / 2,
      (3 * q.1 + (q.2.1 + q.2.2) / 2) - (2 * q.1 + (q.2.1 + q.2.2) / 2) -
        2 * q.1 / 2] = ![q.2.1, q.2.2, 0, 0, 0, 0]
    funext i
    fin_cases i <;> dsimp <;> ring

theorem coordinateMap_section (q : QuotientCoordinates) :
    coordinateMap (alignedSection q) = q := by
  rw [← hProjection_coordinates, hCoordinates_section]
  rfl

open CarterSplitRootCarrierR14 CarterRelativeActionR14
  CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G}

variable (C : RootCoordinates P b D) (J : Finset I)
  (coordinates : X ≃ₗ[ℚ] RationalSpace) (simple : Fin 7 → I)
  (hsimple : ∀ i, coordinates (P.root (simple i)) = coordinateVector i)
  (hJ : J = d4Indices.image simple)

/-- Full-root-space normalizer square. For the original application A and B
are the factor actions of the SAME H-normalizer representative furnished by
the paired-source correspondence. The correction y belongs to the actual
Levi span; no uncorrected ambient Weyl equality is assumed. -/
def NormalizerRootSquare {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) : Prop :=
  ∀ (w : D.W), pairStabilizes C J rho w →
    ∃ (A : ℚ →ₗ[ℚ] ℚ) (B : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ)),
      ∀ x : X, ∃ y ∈ C.rootSpan J,
        hCoordinates (coordinates ((C.rootWeyl w) • x - y)) =
          (A (hCoordinates (coordinates x)).1,
            B (hCoordinates (coordinates x)).2)

include hsimple hJ in
/-- The literal quotient action preserves both blocks as a consequence of
the full-root square, for EVERY actual pair-stabilizing element. -/
theorem preservesBlocks_of_normalizer_square {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hSquare : NormalizerRootSquare C J coordinates rho)
    (w : D.W) (hw : pairStabilizes C J rho w) :
    PreservesBlocks
      ((originalQuotient C J coordinates simple hsimple hJ).toLinearMap.comp
        ((relativeEquiv C J w hw.1).toLinearMap.comp
          (originalQuotient C J coordinates simple hsimple hJ).symm.toLinearMap)) := by
  let e := originalQuotient C J coordinates simple hsimple hJ
  obtain ⟨A, B, hAB⟩ := hSquare w hw
  have hvalue (q : QuotientCoordinates) :
      e (relativeEquiv C J w hw.1 (e.symm q)) =
        hProjection (A q.1, B ![q.2.1, q.2.2, 0, 0, 0, 0]) := by
    let x := coordinates.symm (alignedSection q)
    have hx : e (Submodule.Quotient.mk x) = q := by
      change originalQuotient C J coordinates simple hsimple hJ (Submodule.Quotient.mk x) = q
      rw [originalQuotient_mk]
      simp only [x, coordinates.apply_symm_apply, coordinateMap_section]
    have hrep : e.symm q = Submodule.Quotient.mk x := by
      apply e.injective
      rw [e.apply_symm_apply, hx]
    have hact : e (relativeEquiv C J w hw.1 (e.symm q)) =
        coordinateMap (coordinates ((C.rootWeyl w) • x)) := by
      rw [hrep]
      change e (Submodule.Quotient.mk ((C.rootWeyl w) • x)) = _
      exact originalQuotient_mk C J coordinates simple hsimple hJ _
    obtain ⟨y, hy, hxy⟩ := hAB x
    have hy0 : coordinateMap (coordinates y) = 0 := by
      change y ∈ LinearMap.ker (coordinateMap.comp coordinates.toLinearMap)
      rw [originalMap_kernel C J coordinates simple hsimple hJ]
      exact hy
    have hproject := congrArg hProjection hxy
    rw [hProjection_coordinates, map_sub, map_sub, hy0, sub_zero] at hproject
    have hxin : hCoordinates (coordinates x) =
        (q.1, ![q.2.1, q.2.2, 0, 0, 0, 0]) := by
      simp only [x, coordinates.apply_symm_apply, hCoordinates_section]
    rw [hxin] at hproject
    exact hact.trans hproject
  constructor
  · intro a
    change (e (relativeEquiv C J w hw.1 (e.symm (a, 0)))).2 = 0
    rw [hvalue]
    have hz : (![((0 : ℚ × ℚ).1), (0 : ℚ × ℚ).2, 0, 0, 0, 0] : Fin 6 → ℚ) = 0 := by
      funext i
      fin_cases i <;> rfl
    change (B ![0, 0, 0, 0, 0, 0] 0, B ![0, 0, 0, 0, 0, 0] 1) = (0, 0)
    rw [show (![0, 0, 0, 0, 0, 0] : Fin 6 → ℚ) = 0 from hz, map_zero]
    rfl
  · intro v
    change (e (relativeEquiv C J w hw.1 (e.symm (0, v)))).1 = 0
    rw [hvalue]
    exact map_zero A

include hsimple hJ in
/-- Remove the supplied block outcome in the SAME original Gamma application. -/
theorem gamma_even_from_normalizer_square
    {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (z : I → Lattice)
    (hz : ∀ a, coordinates (P.root a) = integralEmbedding (z a))
    (hSquare : NormalizerRootSquare C J coordinates rho)
    (a : I) (ha : a ∈ Gamma C hgeo longest J rho) : (2 : ℤ) ∣ z a 0 := by
  exact gamma_first_coefficient_even_from_original_coordinates
    C J coordinates simple hsimple hJ hBN hroot hgeo longest rho z hz
    (preservesBlocks_of_normalizer_square C J coordinates simple hsimple hJ rho hSquare) a ha

include hsimple hJ in
/-- Actual s-evaluation follows from the original torus dictionary and the
same normalizer square. The dictionary is not populated by this theorem. -/
theorem gamma_evaluation_from_normalizer_square {K : Type*} [Field K]
    {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (z : I → Lattice)
    (hz : ∀ a, coordinates (P.root a) = integralEmbedding (z a))
    (hSquare : NormalizerRootSquare C J coordinates rho)
    (sEvaluation : I → Kˣ)
    (hevaluation : ∀ a, sEvaluation a = (-1 : Kˣ) ^ (z a 0))
    (a : I) (ha : a ∈ Gamma C hgeo longest J rho) : sEvaluation a = 1 := by
  exact gamma_original_evaluation_one C J coordinates simple hsimple hJ
    hBN hroot hgeo longest rho z hz
    (preservesBlocks_of_normalizer_square C J coordinates simple hsimple hJ rho hSquare)
    sEvaluation hevaluation a ha

end Feit.E7A1D6OriginalNormalizerBlockR58
