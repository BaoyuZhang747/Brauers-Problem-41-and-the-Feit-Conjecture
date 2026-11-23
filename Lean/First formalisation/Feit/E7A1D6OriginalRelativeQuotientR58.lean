import Feit.E7A1D6OriginalRelativeExclusionR57
import Mathlib.LinearAlgebra.Isomorphisms

/-! The SAME nonempty D4 quotient from the original seven-root coordinates.
The ambient coordinate identification and seven simple-root coordinate equations
are supplied, with J their literal four-root subset. The quotient equivalence,
its root square and the original Gamma
evaluation consequence are derived. The actual normalizer/block dictionary
remains separate; no selected positive family or relative-group model is a field. -/
noncomputable section
set_option Elab.async false
open scoped Classical
namespace Feit.E7A1D6OriginalRelativeQuotientR58
open E7OrderSixLattice E7A1D6OriginalRelativeExclusionR57

def d4Indices : Finset (Fin 7) := {1, 2, 3, 4}

def coordinateVector (i : Fin 7) : RationalSpace := Pi.single i 1

/-- Original alpha1,alpha6,alpha7 coordinates on the literal D4 quotient. -/
def coordinateMap : RationalSpace →ₗ[ℚ] QuotientCoordinates where
  toFun x := (x 0 / 2, (x 6 - x 0 / 2, x 5 - x 6 - x 0 / 2))
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

/-- The actual four-root span is exactly the kernel, with no dimension premise. -/
theorem coordinateMap_kernel :
    LinearMap.ker coordinateMap =
      Submodule.span ℚ (coordinateVector '' (d4Indices : Set (Fin 7))) := by
  apply le_antisymm
  · intro x hx
    have hz : coordinateMap x = 0 := hx
    have h0 : x 0 = 0 := by
      have h := congrArg (fun q : QuotientCoordinates => q.1) hz
      change x 0 / 2 = 0 at h
      linarith
    have h6 : x 6 = 0 := by
      have h := congrArg (fun q : QuotientCoordinates => q.2.1) hz
      change x 6 - x 0 / 2 = 0 at h
      rw [h0] at h
      linarith
    have h5 : x 5 = 0 := by
      have h := congrArg (fun q : QuotientCoordinates => q.2.2) hz
      change x 5 - x 6 - x 0 / 2 = 0 at h
      rw [h0, h6] at h
      linarith
    have hs (i : Fin 7) (hi : i ∈ d4Indices) :
        coordinateVector i ∈
          Submodule.span ℚ (coordinateVector '' (d4Indices : Set (Fin 7))) :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    have hd : x = x 1 • coordinateVector 1 + x 2 • coordinateVector 2 +
        x 3 • coordinateVector 3 + x 4 • coordinateVector 4 := by
      funext i
      fin_cases i <;> simp [coordinateVector, h0, h5, h6]
    rw [hd]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (hs 1 (by simp [d4Indices])))
          (Submodule.smul_mem _ _ (hs 2 (by simp [d4Indices]))))
        (Submodule.smul_mem _ _ (hs 3 (by simp [d4Indices]))))
      (Submodule.smul_mem _ _ (hs 4 (by simp [d4Indices])))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change coordinateMap (coordinateVector i) = 0
    have hi' : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      simpa [d4Indices] using hi
    rcases hi' with rfl | rfl | rfl | rfl
    all_goals ext <;> norm_num [coordinateMap, coordinateVector, Pi.single_apply,
      Fin.ofNat, Fin.ext_iff]

/-- An explicit section proves surjectivity on the whole three-dimensional space. -/
theorem coordinateMap_surjective : Function.Surjective coordinateMap := by
  intro q
  refine ⟨![2 * q.1, 0, 0, 0, 0,
    q.2.2 + q.2.1 + 2 * q.1, q.2.1 + q.1], ?_⟩
  change (2 * q.1 / 2,
    (q.2.1 + q.1 - 2 * q.1 / 2,
      q.2.2 + q.2.1 + 2 * q.1 - (q.2.1 + q.1) - 2 * q.1 / 2)) = q
  ext <;> dsimp <;> ring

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

include hsimple hJ in
/-- The kernel is the SAME original rootSpan J, not an independent D4 copy. -/
theorem originalMap_kernel :
    LinearMap.ker (coordinateMap.comp coordinates.toLinearMap) = C.rootSpan J := by
  have himg : coordinates.toLinearMap '' (P.root '' (J : Set I)) =
      coordinateVector '' (d4Indices : Set (Fin 7)) := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      have ha' : a ∈ d4Indices.image simple := by simpa [hJ] using ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha'
      exact ⟨i, hi, (hsimple i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨P.root (simple i), ⟨simple i, ?_, rfl⟩, hsimple i⟩
      simpa [hJ] using (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have hmap : (C.rootSpan J).map coordinates.toLinearMap =
      Submodule.span ℚ (coordinateVector '' (d4Indices : Set (Fin 7))) := by
    rw [RootCoordinates.rootSpan, Submodule.map_span, himg]
  ext x
  change coordinateMap (coordinates x) = 0 ↔ x ∈ C.rootSpan J
  have hk : coordinateMap (coordinates x) = 0 ↔ coordinates x ∈
      Submodule.span ℚ (coordinateVector '' (d4Indices : Set (Fin 7))) := by
    change coordinates x ∈ LinearMap.ker coordinateMap ↔ _
    rw [coordinateMap_kernel]
  rw [hk, ← hmap]
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
    have heq : y = x := coordinates.injective hyx
    simpa [heq] using hy
  · intro hx
    exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩

/-- The original nonempty D4 quotient equivalence is constructed. -/
def originalQuotient : (X ⧸ C.rootSpan J) ≃ₗ[ℚ] QuotientCoordinates :=
  (Submodule.quotEquivOfEq _ _
    (originalMap_kernel C J coordinates simple hsimple hJ).symm).trans
    ((coordinateMap.comp coordinates.toLinearMap).quotKerEquivOfSurjective
      (coordinateMap_surjective.comp coordinates.surjective))

/-- This is the literal quotient map on every original vector. -/
theorem originalQuotient_mk (x : X) :
    originalQuotient C J coordinates simple hsimple hJ (Submodule.Quotient.mk x) =
      coordinateMap (coordinates x) := by
  simp [originalQuotient, LinearMap.comp_apply]

/-- Every original relative root has the same integral-coordinate formula. -/
theorem originalQuotient_root (z : I → Lattice)
    (hz : ∀ a, coordinates (P.root a) = integralEmbedding (z a)) (a : I) :
    originalQuotient C J coordinates simple hsimple hJ (relativeRoot C J a) =
      rootCoordinates (z a) := by
  rw [relativeRoot, Submodule.mkQ_apply, originalQuotient_mk, hz]
  rfl

/-- The block law remains on every actual pair-stabilizing Weyl element.
The quotient and root-square conclusions are no longer supplied. -/
theorem gamma_first_coefficient_even_from_original_coordinates
    {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (z : I → Lattice)
    (hz : ∀ a, coordinates (P.root a) = integralEmbedding (z a))
    (hb : ∀ (w : D.W) (hw : pairStabilizes C J rho w),
      PreservesBlocks
        ((originalQuotient C J coordinates simple hsimple hJ).toLinearMap.comp
          ((relativeEquiv C J w hw.1).toLinearMap.comp
            (originalQuotient C J coordinates simple hsimple hJ).symm.toLinearMap)))
    (a : I) (ha : a ∈ Gamma C hgeo longest J rho) :
    (2 : ℤ) ∣ z a 0 := by
  exact gamma_first_coefficient_even C hBN hroot hgeo longest J rho z
    (originalQuotient C J coordinates simple hsimple hJ)
    (originalQuotient_root C J coordinates simple hsimple hJ z hz) hb a ha

/-- The original node-one torus-evaluation dictionary converts the derived
integer parity to actual s-annihilation. It does not identify the centralizer. -/
theorem gamma_original_evaluation_one {K : Type*} [Field K]
    {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (z : I → Lattice)
    (hz : ∀ a, coordinates (P.root a) = integralEmbedding (z a))
    (hb : ∀ (w : D.W) (hw : pairStabilizes C J rho w),
      PreservesBlocks
        ((originalQuotient C J coordinates simple hsimple hJ).toLinearMap.comp
          ((relativeEquiv C J w hw.1).toLinearMap.comp
            (originalQuotient C J coordinates simple hsimple hJ).symm.toLinearMap)))
    (sEvaluation : I → Kˣ)
    (hevaluation : ∀ a, sEvaluation a = (-1 : Kˣ) ^ (z a 0))
    (a : I) (ha : a ∈ Gamma C hgeo longest J rho) : sEvaluation a = 1 := by
  obtain ⟨k, hk⟩ := gamma_first_coefficient_even_from_original_coordinates
    C J coordinates simple hsimple hJ hBN hroot hgeo longest rho z hz hb a ha
  rw [hevaluation, hk, zpow_mul]
  simp

end Feit.E7A1D6OriginalRelativeQuotientR58
