import Feit.CarterGammaHeckeBasisR25
import Feit.HeckeScalarExtensionR18
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! The finite integral orbit span of the SAME prescribed generic Hecke module.
The original-system application derives the finite algebra and compatible action.
No stable lattice, spanning set or free lattice is supplied. -/
noncomputable section
namespace Feit.CarterGammaHeckeStableLatticeR25

section OrbitSpan

variable (O K A V : Type*) [CommRing O] [Field K] [Ring A]
  [Module O A] [AddCommGroup V] [Module K V] [Module O V] [Module A V]
  [IsScalarTower O A V] [Module.Finite O A] [FiniteDimensional K V]

/-- A finite algebra orbit span, formed from an internally chosen basis of SAME V. -/
theorem exists_finite_stable_span :
    ∃ L : Submodule O V, L.FG ∧ Submodule.span K (L : Set V) = ⊤ ∧
      ∀ (a : A) (v : V), v ∈ L → a • v ∈ L := by
  let bV := Module.finBasis K V
  let N : Submodule A V := Submodule.span A (Set.range bV)
  refine ⟨N.restrictScalars O, ?_, ?_, ?_⟩
  · exact (Submodule.fg_span (Set.finite_range bV)).restrictScalars
  · apply le_antisymm le_top
    rw [← bV.span_eq]
    apply Submodule.span_mono
    intro v hv
    exact Submodule.subset_span hv
  · intro a v hv
    exact N.smul_mem a hv

end OrbitSpan

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 CarterGammaCoxeterWordsR18
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)

local notation "H" => generated (simple C hBN hroot hgeo longest J rho T hT)
local notation "M" => CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin

variable (O K : Type*) [CommRing O] [Field K] [Algebra O K] (q : T → O)
  (hodd : ∀ i j, ¬Even ((CarterGammaCoxeterPresentationR17.matrix
    C hBN hroot hgeo longest J rho T hT hlin) i j) → q i = q j)
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (rhoGeneric : CoxeterHeckePresentationR2.Algebra K
    (CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin)
    (fun i => algebraMap O K (q i)) →ₐ[K] Module.End K V)

local notation "HO" => CoxeterHeckePresentationR2.Algebra O M q

include hJ hext hgen hodd in
/-- The SAME generic action admits a finite stable O-submodule spanning SAME V over K. -/
theorem exists_stable_lattice :
    letI := Module.restrictScalars O K V
    ∃ L : Submodule O V, L.FG ∧ Submodule.span K (L : Set V) = ⊤ ∧
      ∀ (a : HO) (v : V), v ∈ L →
        rhoGeneric (HeckeScalarExtensionR18.coefficientMap O K M q a) v ∈ L := by
  letI := Module.restrictScalars O K V
  letI := IsScalarTower.restrictScalars O K V
  letI : Fintype H := Fintype.ofFinite _
  letI : Module.Finite O HO := Module.Finite.of_basis
    (CarterGammaHeckeBasisR25.basis C hBN hroot hgeo longest J hJ rho T hT hlin
      hext hgen O q hodd)
  let alpha : HO →ₐ[O] Module.End K V :=
    (rhoGeneric.restrictScalars O).comp (HeckeScalarExtensionR18.coefficientMap O K M q)
  letI : Module HO V := Module.compHom V alpha.toRingHom
  letI : IsScalarTower O HO V := ⟨fun c a v => by
    change alpha (c • a) v = c • alpha a v
    rw [map_smul]
    rfl⟩
  obtain ⟨L, hFG, hspan, hstable⟩ := exists_finite_stable_span O K HO V
  refine ⟨L, hFG, hspan, ?_⟩
  intro a v hv
  exact hstable a v hv

include hJ hext hgen hodd in
/-- Over a PID fraction-field pair, the constructed span has a finite O-basis. -/
theorem exists_stable_free_lattice [IsDomain O] [IsPrincipalIdealRing O]
    [IsFractionRing O K] :
    letI := Module.restrictScalars O K V
    ∃ L : Submodule O V, L.FG ∧ Submodule.span K (L : Set V) = ⊤ ∧
      (∀ (a : HO) (v : V), v ∈ L →
        rhoGeneric (HeckeScalarExtensionR18.coefficientMap O K M q a) v ∈ L) ∧
      ∃ n : ℕ, Nonempty (Module.Basis (Fin n) O L) := by
  letI := Module.restrictScalars O K V
  letI := IsScalarTower.restrictScalars O K V
  obtain ⟨L, hFG, hspan, hstable⟩ := exists_stable_lattice
    C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen O K q hodd rhoGeneric
  letI : Module.Finite O L := Module.Finite.of_fg hFG
  letI : Module.IsTorsionFree O V := Module.IsTorsionFree.trans_faithfulSMul O K V
  obtain ⟨n, bL⟩ := (Module.basisOfFiniteTypeTorsionFree' : Σ n : ℕ, Module.Basis (Fin n) O L)
  exact ⟨L, hFG, hspan, hstable, n, ⟨bL⟩⟩

end Feit.CarterGammaHeckeStableLatticeR25
