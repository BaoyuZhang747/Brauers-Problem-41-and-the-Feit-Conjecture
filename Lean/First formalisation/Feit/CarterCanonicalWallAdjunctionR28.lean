import Feit.CanonicalSourceThetaAdjunctionR28
import Feit.CarterCanonicalSourceNormalizationInputR28
import Feit.CarterExtensionOffGammaRawNormR25

/-! The canonical normalized wall operators are self-adjoint for the SAME
Xi-induced form. Lift-square covariance is derived from the actual coinduced
function law and Levi projection. Only the precise canonical source facts are
inputs; neither an induced adjunction nor a raw norm is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterCanonicalWallAdjunctionR28
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaWordMinimumR17
open CarterCanonicalSourceNormalizationInputR28 CyclicLiftQuotientR14
open CyclicLiftSourceTransportR14 FiniteFunctionHermitianAverageR25
open CarterExtensionOffGammaRawNormR25 RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

private theorem coind_square_covariance (geom : StandardLeviSplits C)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (m : G) (S : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (hsq : m * m ∈ C.levi J)
    (hSquare : ∀ v, S (S v) = rho ⟨m * m, hsq⟩ v)
    (f : standardInducedSpace C geom J hJ rho) (x : G) :
    f.val ((m * m) * x) = S (S (f.val x)) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (geom.full J hJ).normal
  let l : C.levi J := ⟨m * m, hsq⟩
  have hproj : (geom.full J hJ).projection (Subgroup.inclusion le_sup_left l) = l :=
    ParabolicLeviProjectionR13.projection_levi
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      (geom.full J hJ).disjoint (geom.full J hJ).product l
  have hf := f.property (Subgroup.inclusion le_sup_left l) x
  change f.val ((m * m) * x) =
    rho ((geom.full J hJ).projection (Subgroup.inclusion le_sup_left l)) (f.val x) at hf
  rw [hproj] at hf
  exact hf.trans (hSquare (f.val x)).symm

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (phi : MulAut G) (n : G)
  (Xi : Representation ℂ (carrier phi (C.levi J) n) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom phi (C.levi J) n l) = rho l)
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)

local notation "R" => CarterOriginalCommutantInterfaceR25.action
  C (standardGeometry C hgeo) J hJ rho
local notation "CP" => standardInducedSpace C (standardGeometry C hgeo) J hJ rho
local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "pair" => extensionPair C (standardGeometry C hgeo) J hJ rho phi n Xi hext

/-- The prescribed original wall generator is self-adjoint for the form from
the chosen Xi. Its source square need only be the actual rho(m²). -/
theorem wall_extension_adjoint (A : T → IntertwiningMap R R) (param : T → ℚ)
    (S : T → (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (alpha : T → ℝ)
    (hNorm : CanonicalWallNormalization C hBN hroot hgeo longest J hJ rho
      phi n Xi T hT A param S alpha) (i : T) (f g : CP) :
    pair (A i f) g = pair f (A i g) := by
  letI : Fintype (carrier phi (C.levi J) n) := Fintype.ofFinite _
  obtain ⟨hSource, _, _, hA⟩ := hNorm i
  obtain ⟨_, hn, hsq, _, hSquare, hUnitary⟩ := hSource
  have hS : ∀ v w, valuePair (fun a => Xi a) (S i v) (S i w) =
      valuePair (fun a => Xi a) v w := hUnitary
  have hs : ∀ x, g.val ((C.representative (s i) * C.representative (s i)) * x) =
      S i (S i (g.val x)) :=
    coind_square_covariance C (standardGeometry C hgeo) J hJ rho
      (C.representative (s i)) (S i) hsq hSquare g
  have hpair := CanonicalSourceThetaAdjunctionR28.real_scaled_source_theta_adjoint
    (fun a => Xi a) (C.radical b J) (C.representative (s i)) (S i) hS
    (alpha i) f.val g.val
    (CarterOriginalAveragesR15.original_coind_left_invariant C (standardGeometry C hgeo) J hJ rho f)
    (CarterOriginalAveragesR15.original_coind_left_invariant C (standardGeometry C hgeo) J hJ rho g) hs
  have hval (v : CP) : (A i v).val =
      (alpha i : ℂ) • (fun x => S i (theta (K := ℂ) (C.radical b J)
        (C.representative (s i)) v.val x)) := funext (hA v)
  rw [extensionPair_value, extensionPair_value, hval f, hval g]
  exact congrArg (fun z : ℂ => (Nat.card (C.parabolic b J) : ℂ)⁻¹ * z) hpair

end Feit.CarterCanonicalWallAdjunctionR28
