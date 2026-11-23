import Feit.CarterGammaLongestAdjunctionR28

/-! The original Gamma raw norm from the canonical longest normalization.
The complex phase is retained through normSq. The multiplicative identity
avoids division by the Hecke parameter product and natural subtraction.
All functions, generators, source maps and the Xi form are the prescribed
ones; source applicability remains the explicit canonical input. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGammaCanonicalRawPairingR28
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 InvolutionWordLengthR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterCanonicalSourceNormalizationInputR28 CyclicLiftQuotientR14
open CyclicLiftSourceTransportR14 CarterExtensionOffGammaRawNormR25
open FiniteFunctionHermitianAverageR25 CarterReducedRawValueR25
open RadicalAverageTranslationR14 CoxeterHeckePresentationR2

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
  (hextreme : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ q ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T q)
  (phi : MulAut G) (n : G)
  (Xi : Representation ℂ (carrier phi (C.levi J) n) (Fin d → ℂ))
  (hext : ∀ a : C.levi J, Xi (lowerHom phi (C.levi J) n a) = rho a)

local instance carrierFintype : Fintype (carrier phi (C.levi J) n) := Fintype.ofFinite _

local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "W" => generated s
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C hBN hroot hgeo longest J rho T hT hlin
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hextreme hgen
local notation "R" => CarterOriginalCommutantInterfaceR25.action
  C (standardGeometry C hgeo) J hJ rho
local notation "CP" => standardInducedSpace C (standardGeometry C hgeo) J hJ rho
local notation "fp" => finitePair (fun a => Xi a)

include hext in
/-- The stabilizing Gamma factor of the manuscript raw norm, on the original
induced functions and the SAME Xi form. The normalization is independent of
the conclusion and retains its potentially nonreal longest phase. -/
theorem canonical_raw_pairing {F : Type*} [Field F] [Fintype F]
    (pin : SplitFieldPinning C F) (hproduct : ReducedWordProduct C)
    (hG1 : FullToReducedGeometry C)
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (S : T → (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (alpha : T → ℝ)
    (hWall : CanonicalWallNormalization C hBN hroot hgeo longest J hJ rho
      phi n Xi T hT A param S alpha)
    (q : T → ℂ) (hodd : ∀ i j, ¬Even (M i j) → q i = q j)
    (Psi : CoxeterHeckePresentationR2.Algebra ℂ M q →ₐ[ℂ] IntertwiningMap R R)
    (hPsi : ∀ i, Psi (generator ℂ M q i) = A i)
    (l : List T) (hl : (cs).IsReduced l)
    (hmax : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l))
    (Slong : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (along : ℂ)
    (hLong : CanonicalLongestNormalization C hBN hroot hgeo longest J hJ rho
      phi n Xi T hT A param l Slong along) (f g : CP) :
    let w := wordProd s l
    let t := word (fun i => (A i).toLinearMap) l
    (((l.map (fun i => (param i : ℝ))).prod : ℝ) : ℂ) *
        fp (rawSum (C.reducedU J w) (C.representative w) f.val)
          (rawSum (C.reducedU J w) (C.representative w) g.val) =
      (Nat.card (C.inversionU w) : ℂ) * fp f.val (((t ^ 2) g).val) := by
  dsimp only
  let w : D.W := wordProd s l
  let t : Module.End ℂ CP := word (fun i => (A i).toLinearMap) l
  let thetaW : (G → Fin d → ℂ) →ₗ[ℂ] (G → Fin d → ℂ) :=
    theta (K := ℂ) (C.radical b J) (C.representative w)
  let N : ℕ := Nat.card (C.inversionU w)
  let paramProd : ℝ := (l.map (fun i => (param i : ℝ))).prod
  have hw : C.imageSimple w J = J :=
    (CarterGammaWordActionR17.generated_le_invariant C hBN hroot hgeo longest
      J rho T hT (wordElement s l).property).1
  have hraw (v : CP) : rawSum (C.reducedU J w) (C.representative w) v.val =
      (N : ℂ) • thetaW v.val := by
    have hh := rawSum_reduced_value C pin hproduct hG1 (standardGeometry C hgeo)
      J J hJ hJ w hw (C.lift w) (C.lift_quotient w) rho v
    rw [← CarterOriginalIndexR15.inversion_card C pin hproduct w] at hh
    exact hh
  obtain ⟨_, _, hSource, hNorm, hValue⟩ := hLong
  obtain ⟨_, _, _, _, _, hUnitary⟩ := hSource
  have hUnit : ∀ v z, valuePair (fun a => Xi a) (Slong v) (Slong z) =
      valuePair (fun a => Xi a) v z := hUnitary
  have hval (v : CP) : (t v).val = along • (fun x => Slong (thetaW v.val x)) :=
    funext (hValue v)
  have hunitPair : fp (fun x => Slong (thetaW f.val x))
      (fun x => Slong (thetaW g.val x)) = fp (thetaW f.val) (thetaW g.val) := by
    unfold finitePair
    apply Finset.sum_congr rfl
    intro x _
    exact hUnit _ _
  have hnorm : starRingEnd ℂ along * along = (paramProd : ℂ) * (N : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self]
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using
      congrArg (fun x : ℝ => (x : ℂ)) hNorm
  have ht : fp (t f).val (t g).val =
      (paramProd : ℂ) * (N : ℂ) * fp (thetaW f.val) (thetaW g.val) := by
    rw [hval f, hval g, finitePair_smul_left, finitePair_smul_right, hunitPair]
    rw [← mul_assoc, hnorm]
  have hrawPair : fp (rawSum (C.reducedU J w) (C.representative w) f.val)
      (rawSum (C.reducedU J w) (C.representative w) g.val) =
      (N : ℂ) * (N : ℂ) * fp (thetaW f.val) (thetaW g.val) := by
    rw [hraw f, hraw g, finitePair_smul_left, finitePair_smul_right, map_natCast]
    exact (mul_assoc _ _ _).symm
  have hadj := CarterGammaLongestAdjunctionR28.longest_extension_adjoint
    C hBN hroot hgeo longest J hJ rho T hT hlin hextreme hgen phi n Xi hext
    A param S alpha hWall q hodd Psi hPsi l hl hmax f (t g)
  rw [extensionPair_value, extensionPair_value] at hadj
  have hc : (Nat.card (C.parabolic b J) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hpair : fp (t f).val (t g).val = fp f.val (((t ^ 2) g).val) := by
    have hh := mul_left_cancel₀ hc hadj
    simpa only [pow_two, Module.End.mul_apply] using hh
  change (paramProd : ℂ) * fp
    (rawSum (C.reducedU J w) (C.representative w) f.val)
    (rawSum (C.reducedU J w) (C.representative w) g.val) =
      (N : ℂ) * fp f.val (((t ^ 2) g).val)
  rw [← hpair, hrawPair, ht]
  ring

end Feit.CarterGammaCanonicalRawPairingR28
