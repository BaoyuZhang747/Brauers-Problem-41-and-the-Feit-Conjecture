import Feit.CarterGammaHeckeStableLatticeR25
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Integral matrices for the SAME prescribed generic Hecke module.
The stable lattice, both bases, rank and coefficient comparison are derived.
No integral matrix, replacement action or irreducible specialization is supplied. -/
noncomputable section
namespace Feit.CarterGammaHeckeIntegralMatricesR25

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

local notation "M" => CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin

variable (O K : Type*) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] (q : T → O)
  (hodd : ∀ i j, ¬Even ((CarterGammaCoxeterPresentationR17.matrix
    C hBN hroot hgeo longest J rho T hT hlin) i j) → q i = q j)
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (rhoGeneric : CoxeterHeckePresentationR2.Algebra K
    (CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin)
    (fun i => algebraMap O K (q i)) →ₐ[K] Module.End K V)

local notation "HO" => CoxeterHeckePresentationR2.Algebra O M q

include hJ hext hgen hodd in
/-- One integral matrix family, with literal coefficient extension to SAME V. -/
theorem exists_integral_matrices :
    letI := Module.restrictScalars O K V
    ∃ (L : Submodule O V) (n : ℕ) (bO : Module.Basis (Fin n) O L)
      (bK : Module.Basis (Fin n) K V)
      (A : HO →ₐ[O] Matrix (Fin n) (Fin n) O),
      L.FG ∧ Submodule.span K (L : Set V) = ⊤ ∧
      (∀ i, bK i = (bO i : V)) ∧ n = Module.finrank K V ∧
      (∀ a : HO, (A a).map (algebraMap O K) =
        LinearMap.toMatrix bK bK
          (rhoGeneric (HeckeScalarExtensionR18.coefficientMap O K M q a))) ∧
      (∀ i : T,
        (A (CoxeterHeckePresentationR2.generator O M q i) - q i • 1) *
          (A (CoxeterHeckePresentationR2.generator O M q i) + 1) = 0) := by
  classical
  letI := Module.restrictScalars O K V
  letI := IsScalarTower.restrictScalars O K V
  obtain ⟨L, hFG, hspan, hstable, n, ⟨bO⟩⟩ :=
    CarterGammaHeckeStableLatticeR25.exists_stable_free_lattice
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen O K q hodd rhoGeneric
  have hliO : LinearIndependent O (fun i : Fin n => (bO i : V)) :=
    bO.linearIndependent.map' L.subtype L.ker_subtype
  have hliK : LinearIndependent K (fun i : Fin n => (bO i : V)) :=
    (LinearIndependent.iff_fractionRing O K).mp hliO
  have hspanO : Submodule.span O (Set.range fun i : Fin n => (bO i : V)) = L := by
    calc
      Submodule.span O (Set.range fun i : Fin n => (bO i : V)) =
          (Submodule.span O (Set.range bO)).map L.subtype := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      _ = L := by rw [bO.span_eq, Submodule.map_subtype_top]
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun i : Fin n => (bO i : V)) := by
    rw [← Submodule.span_span_of_tower O, hspanO, hspan]
  let bK : Module.Basis (Fin n) K V := Module.Basis.mk hliK hsp
  have hbK (i : Fin n) : bK i = (bO i : V) := Module.Basis.mk_apply hliK hsp i
  have hcoord (x : L) (i : Fin n) :
      bK.repr (x : V) i = algebraMap O K (bO.repr x i) := by
    apply bK.linearIndependent.eq_coords_of_eq
    calc
      ∑ j, bK.repr (x : V) j • bK j = (x : V) := bK.sum_repr (x : V)
      _ = ∑ j, algebraMap O K (bO.repr x j) • bK j := by
        have hx := congrArg L.subtype (bO.sum_repr x)
        simpa only [map_sum, map_smul, hbK, algebraMap_smul, Submodule.subtype_apply] using hx.symm
  let alpha : HO →ₐ[O] Module.End K V :=
    (rhoGeneric.restrictScalars O).comp (HeckeScalarExtensionR18.coefficientMap O K M q)
  let alphaL : HO →ₐ[O] Module.End O L :=
    { toFun := fun a => ((alpha a).restrictScalars O).restrict (hstable a)
      map_zero' := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change alpha 0 (x : V) = 0
        exact congrArg (fun f : Module.End K V => f (x : V)) alpha.map_zero
      map_one' := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change alpha 1 (x : V) = (x : V)
        exact congrArg (fun f : Module.End K V => f (x : V)) alpha.map_one
      map_add' := by
        intro a a'
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change alpha (a + a') (x : V) = alpha a (x : V) + alpha a' (x : V)
        exact congrArg (fun f : Module.End K V => f (x : V)) (alpha.map_add a a')
      map_mul' := by
        intro a a'
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change alpha (a * a') (x : V) = alpha a (alpha a' (x : V))
        exact congrArg (fun f : Module.End K V => f (x : V)) (alpha.map_mul a a')
      commutes' := by
        intro c
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change alpha (algebraMap O HO c) (x : V) = c • (x : V)
        exact congrArg (fun f : Module.End K V => f (x : V)) (alpha.commutes c) }
  let A : HO →ₐ[O] Matrix (Fin n) (Fin n) O :=
    (LinearMap.toMatrixAlgEquiv bO).toAlgHom.comp alphaL
  refine ⟨L, n, bO, bK, A, hFG, hspan, hbK, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis bK).symm
  · intro a
    ext i j
    change algebraMap O K ((LinearMap.toMatrix bO bO (alphaL a)) i j) =
      (LinearMap.toMatrix bK bK
        (rhoGeneric (HeckeScalarExtensionR18.coefficientMap O K M q a))) i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    calc
      algebraMap O K (bO.repr (alphaL a (bO j)) i) =
          bK.repr ((alphaL a (bO j) : L) : V) i := (hcoord _ i).symm
      _ = bK.repr
          (rhoGeneric (HeckeScalarExtensionR18.coefficientMap O K M q a) (bK j)) i := by
        rw [hbK]
        rfl
  · intro i
    have hscalar : A (algebraMap O HO (q i)) = q i • (1 : Matrix (Fin n) (Fin n) O) :=
      (A.commutes (q i)).trans (Algebra.algebraMap_eq_smul_one (q i))
    have h := congrArg A (CoxeterHeckePresentationR2.quadratic O M q i)
    simpa only [map_mul, map_sub, map_add, map_one, map_zero, hscalar] using h

end Feit.CarterGammaHeckeIntegralMatricesR25
