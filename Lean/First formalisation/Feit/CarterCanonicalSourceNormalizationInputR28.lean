import Feit.CarterOriginalNormalizedHeckeInputR28
import Feit.CyclicLiftSourceHermitianR25

/-! Canonical source normalization on the SAME original induced carrier.

Carter 10.1.4, 10.3.2--10.3.4 and 10.8.2--10.8.3 retain the actual lift,
source intertwiner, theta average and normalized Hecke basis. The wall scalar
is real with either sign; the longest scalar may have a root-of-unity phase.
For an involutive stabilizing element, the source square is rho(m*m), not 1.

Preservation of the SAME Xi source form is a standard Schur consequence of
the canonical inverse-pair normalization and source irreducibility, as recorded
in the reference boundary. It is not a verbatim isometry theorem in Carter.
Source applicability requires the actual irreducible cuspidal rho, the Xi
restriction identity, and all original root/Hecke identifications. These
generalized predicates have no asserted inhabitants. No wall adjunction,
longest scalar, raw norm or opposition conclusion is supplied.
-/
noncomputable section
namespace Feit.CarterCanonicalSourceNormalizationInputR28
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaWordMinimumR17
open CarterCoefficientIntertwinerR15 RadicalAverageTranslationR14
open InvolutionWordLengthR17 CyclicLiftQuotientR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (phi : MulAut G) (n : G)
  (Xi : Representation ℂ (carrier phi (C.levi J) n) (Fin d → ℂ))

local notation "H" => CyclicLiftSourceHermitianR25.sourceForm phi (C.levi J) n Xi
local notation "R" => CarterOriginalCommutantInterfaceR25.action
  C (standardGeometry C hgeo) J hJ rho
local notation "CP" => standardInducedSpace C (standardGeometry C hgeo) J hJ rho

/-- Canonical involutive source facts; isometry has the stated Schur provenance. -/
def CanonicalSourceAt (w : D.W) (S : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) : Prop :=
  w * w = 1 ∧
  ∃ hn : C.representative w ∈ Subgroup.normalizer (C.levi J : Set G),
    ∃ hsq : C.representative w * C.representative w ∈ C.levi J,
      (∀ (l : C.levi J) (v : Fin d → ℂ),
        S (rho (inverseLeviAction (C.levi J) (C.representative w) hn l) v) =
          rho l (S v)) ∧
      (∀ v : Fin d → ℂ, S (S v) =
        rho ⟨C.representative w * C.representative w, hsq⟩ v) ∧
      (∀ v z : Fin d → ℂ, H (S v) (S z) = H v z)

variable (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)

local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "hs" => simple_square C hBN hroot hgeo longest J rho T hT

/-- The original wall operator with its signed real canonical normalization. -/
def CanonicalWallNormalization (A : T → IntertwiningMap R R) (param : T → ℚ)
    (S : T → (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (alpha : T → ℝ) : Prop :=
  ∀ i : T,
    CanonicalSourceAt C J rho phi n Xi (s i) (S i) ∧
    alpha i ≠ 0 ∧
    alpha i ^ 2 = (param i : ℝ) * (Nat.card (C.inversionU (s i)) : ℝ) ∧
    ∀ (f : CP) (x : G), (A i f).val x =
      (alpha i : ℂ) • S i (theta (K := ℂ) (C.radical b J)
        (C.representative (s i)) f.val x)

/-- The SAME reduced longest word, including its complex canonical phase. -/
def CanonicalLongestNormalization (A : T → IntertwiningMap R R) (param : T → ℚ)
    (l : List T) (S : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (alpha : ℂ) : Prop :=
  l.length = length s hs (wordElement s l) ∧
  (∀ v : generated s, length s hs v ≤ l.length) ∧
  CanonicalSourceAt C J rho phi n Xi (wordProd s l) S ∧
  Complex.normSq alpha = ((l.map (fun i => (param i : ℝ))).prod) *
    (Nat.card (C.inversionU (wordProd s l)) : ℝ) ∧
  ∀ (f : CP) (x : G),
    (CoxeterHeckePresentationR2.word (fun i => (A i).toLinearMap) l f).val x =
      alpha • S (theta (K := ℂ) (C.radical b J)
        (C.representative (wordProd s l)) f.val x)

end Feit.CarterCanonicalSourceNormalizationInputR28
