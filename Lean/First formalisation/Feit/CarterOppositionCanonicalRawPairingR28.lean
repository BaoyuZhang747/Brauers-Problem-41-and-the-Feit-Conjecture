import Feit.CarterGammaLongestAdjunctionR28
import Feit.CarterOppositionLengthR28
import Feit.CarterLiftCompositionR15
import Feit.CoefficientThetaCompositionR17

/-! The full opposition raw pairing at the prescribed original lift.
The second lift is chosen so that its product with the canonical Gamma lift
is literally the prescribed n. The moving offGamma norm acts on the original
longest operator output. No multiplicative representative section, source
invariance under opposition, or new norm input is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterOppositionCanonicalRawPairingR28
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 InvolutionWordLengthR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterCanonicalSourceNormalizationInputR28 CyclicLiftQuotientR14
open CyclicLiftSourceTransportR14 CarterExtensionOffGammaRawNormR25
open FiniteFunctionHermitianAverageR25 CarterReducedRawValueR25
open RadicalAverageTranslationR14 CoxeterHeckePresentationR2
open CarterOppositionQuotientR24 CarterOppositionGammaFactorR24
open CarterOffGammaRawNormR25 CarterArbitraryMovingThetaR15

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
  (phi : MulAut G) (n0 : D.N)
  (Xi : Representation ℂ (carrier phi (C.levi J) (n0 : G)) (Fin d → ℂ))
  (hext : ∀ a : C.levi J, Xi (lowerHom phi (C.levi J) (n0 : G) a) = rho a)

local instance carrierFintype : Fintype (carrier phi (C.levi J) (n0 : G)) := Fintype.ofFinite _
local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "hs" => simple_square C hBN hroot hgeo longest J rho T hT
local notation "W" => generated s
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C hBN hroot hgeo longest J rho T hT hlin
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hextreme hgen
local notation "geom" => standardGeometry C hgeo
local notation "opp" => opposition C (standardLongest C longest) J
local notation "R" => CarterOriginalCommutantInterfaceR25.action C geom J hJ rho
local notation "CP" => standardInducedSpace C geom J hJ rho
local notation "fp" => finitePair (fun a => Xi a)

include hext in
/-- The original opposition norm, with parameter product and cardinalities
kept multiplicative until their exact integer q-exponents are attached. -/
theorem opposition_raw_pairing {F : Type*} [Field F] [Fintype F]
    (pin : SplitFieldPinning C F) (hproduct : ReducedWordProduct C)
    (hcomm : OrderedCommutators C) (hG1 : FullToReducedGeometry C)
    (hG2 : AdditiveRootProduct C)
    (htwo : FixedBaseTwoConstituents C geom (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C geom (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C geom (standardLongest C longest))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
    (hn0 : QuotientGroup.mk' (D.B.subgroupOf D.N) n0 = opp)
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (S : T → (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (alpha : T → ℝ)
    (hWall : CanonicalWallNormalization C hBN hroot hgeo longest J hJ rho
      phi (n0 : G) Xi T hT A param S alpha)
    (q : T → ℂ) (hodd : ∀ i j, ¬Even (M i j) → q i = q j)
    (Psi : CoxeterHeckePresentationR2.Algebra ℂ M q →ₐ[ℂ] IntertwiningMap R R)
    (hPsi : ∀ i, Psi (generator ℂ M q i) = A i)
    (l : List T) (hl : (cs).IsReduced l)
    (hmax : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l))
    (Slong : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (along : ℂ)
    (hLong : CanonicalLongestNormalization C hBN hroot hgeo longest J hJ rho
      phi (n0 : G) Xi T hT A param l Slong along) (f g : CP) :
    let t := word (fun i => (A i).toLinearMap) l
    (((l.map (fun i => (param i : ℝ))).prod : ℝ) : ℂ) *
        fp (rawSum (C.reducedU J opp) (n0 : G) f.val)
          (rawSum (C.reducedU J opp) (n0 : G) g.val) =
      ((Fintype.card F ^ C.coxeter.length opp : ℕ) : ℂ) * fp f.val (((t ^ 2) g).val) := by
  dsimp only
  let w0 : W := wordElement s l
  let w : D.W := w0
  let u : D.W := offGamma C hBN hroot hgeo longest J rho T hT w0
  let mw : D.N := C.lift w
  let mu : D.N := n0 * mw⁻¹
  let t : Module.End ℂ CP := word (fun i => (A i).toLinearMap) l
  let Nw : ℕ := Fintype.card F ^ C.coxeter.length w
  let Nu : ℕ := Fintype.card F ^ C.coxeter.length u
  let Nd : ℕ := Fintype.card F ^ C.coxeter.length opp
  let pp : ℝ := (l.map (fun i => (param i : ℝ))).prod
  let rawU := rawSum (V := Fin d → ℂ) (C.reducedU J u) (mu : G)
  let rawD := rawSum (V := Fin d → ℂ) (C.reducedU J opp) (n0 : G)
  have hw : C.imageSimple w J = J :=
    (CarterGammaWordActionR17.generated_le_invariant C hBN hroot hgeo longest
      J rho T hT w0.property).1
  have hwi : C.imageSimple w⁻¹ J = J :=
    (CarterGammaWordActionR17.generated_le_invariant C hBN hroot hgeo longest
      J rho T hT (w0⁻¹).property).1
  have hu : C.imageSimple u J = J :=
    offGamma_imageSimple C hBN hroot hgeo longest J hJ rho T hT hminus w0
  have hd : C.imageSimple opp J = J :=
    opposition_imageSimple C (standardLongest C longest) J hJ hminus
  have huw : u * w = opp := by dsimp [u, offGamma, w]; group
  have hlen : C.coxeter.length (u * w) = C.coxeter.length u + C.coxeter.length w := by
    rw [huw]
    have hh := CarterOppositionLengthR28.length_opposition_mul_add
      C (standardLongest C longest) J hJ hminus w⁻¹ hwi
    rw [C.coxeter.length_inv] at hh
    exact hh.symm
  have hcount : Nd = Nu * Nw := by
    change Fintype.card F ^ C.coxeter.length opp = _
    rw [← huw, hlen, pow_add]
  have hcountC : (Nd : ℂ) = (Nu : ℂ) * (Nw : ℂ) := by exact_mod_cast hcount
  have hmw : QuotientGroup.mk' (D.B.subgroupOf D.N) mw = w := C.lift_quotient w
  have hmu : QuotientGroup.mk' (D.B.subgroupOf D.N) mu = u := by
    change QuotientGroup.mk' (D.B.subgroupOf D.N) (n0 * mw⁻¹) = _
    rw [map_mul, map_inv, hn0, hmw]
    rfl
  have hcomp (v : CP) : theta (K := ℂ) (C.radical b J) (mu : G)
      (theta (K := ℂ) (C.radical b J) (mw : G) v.val) =
        theta (K := ℂ) (C.radical b J) (n0 : G) v.val := by
    have hh := CarterLiftCompositionR15.full_comp_lifts C hBN hroot geom hG1 hG2
      J J J hJ hJ hJ u w hw hu hlen mu mw hmu hmw rho v
    simpa only [mu, inv_mul_cancel_right] using hh
  have hrawU (v : CP) : rawU v.val =
      (Nu : ℂ) • theta (K := ℂ) (C.radical b J) (mu : G) v.val :=
    rawSum_reduced_value C pin hproduct hG1 geom J J hJ hJ u hu mu hmu rho v
  have hrawD (v : CP) : rawD v.val =
      (Nd : ℂ) • theta (K := ℂ) (C.radical b J) (n0 : G) v.val :=
    rawSum_reduced_value C pin hproduct hG1 geom J J hJ hJ opp hd n0 hn0 rho v
  obtain ⟨hred0, hmax0, hSource, hNorm, hValue⟩ := hLong
  obtain ⟨_, _, _, _, _, hUnitary⟩ := hSource
  have hval (v : CP) : (t v).val = along • Slong.toLinearMap.compLeft G
      (theta (K := ℂ) (C.radical b J) (mw : G) v.val) := funext (hValue v)
  have hcompose (v : CP) : (Nw : ℂ) • rawU (t v).val =
      along • Slong.toLinearMap.compLeft G (rawD v.val) := by
    rw [hrawU, hval, map_smul, CoefficientThetaCompositionR17.theta_compLeft, hcomp,
      hrawD, map_smul, smul_smul, smul_smul, smul_smul, hcountC]
    congr 1
    ring
  have hnorm : starRingEnd ℂ along * along = (pp : ℂ) * (Nw : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self]
    rw [CarterOriginalIndexR15.inversion_card C pin hproduct] at hNorm
    change Complex.normSq along = pp * (Nw : ℝ) at hNorm
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using
      congrArg (fun x : ℝ => (x : ℂ)) hNorm
  have hunitPair : fp (Slong.toLinearMap.compLeft G (rawD f.val))
      (Slong.toLinearMap.compLeft G (rawD g.val)) = fp (rawD f.val) (rawD g.val) := by
    unfold finitePair
    apply Finset.sum_congr rfl
    intro x _
    exact hUnitary _ _
  have hpaired := congrArg₂ (fun a b : G → Fin d → ℂ => fp a b) (hcompose f) (hcompose g)
  simp only [finitePair_smul_left, finitePair_smul_right, map_natCast] at hpaired
  rw [hunitPair] at hpaired
  have hNw : (Nw : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
  have hscaled : (Nw : ℂ) * fp (rawU (t f).val) (rawU (t g).val) =
      (pp : ℂ) * fp (rawD f.val) (rawD g.val) := by
    apply mul_left_cancel₀ hNw
    calc
      _ = (starRingEnd ℂ along * along) * fp (rawD f.val) (rawD g.val) := by
        simpa only [mul_left_comm, mul_assoc] using hpaired
      _ = _ := by rw [hnorm]; ring
  have hoff0 := offGamma_extension_raw_norm
    (C := C) (J := J) (hJ := hJ) (rho := rho) (phi := phi) (n := (n0 : G))
    (Xi := Xi) (hext := hext) (hBN := hBN) (hroot := hroot) (hgeo := hgeo)
    (longest := longest) (htwo := htwo) (hunramified := hunramified) (hequal := hequal)
    (pin := pin) (hproduct := hproduct) (hcomm := hcomm) (hG1 := hG1) (hG2 := hG2)
    (hirr := hirr) (hcusp := hcusp) (T := T) (hT := hT) (hextreme := hextreme)
    (hgen := hgen) (hminus := hminus) (w := w0)
    (hmax := fun v => (hmax0 v).trans_eq hred0) (m := mu) (hm := hmu)
    (f := t f) (g := t g)
  dsimp only at hoff0
  rw [transportedExtensionPair_value, extensionPair_value] at hoff0
  have hPc : (Nat.card (C.parabolic b J) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hoff : fp (rawU (t f).val) (rawU (t g).val) =
      (Nu : ℂ) * fp (t f).val (t g).val := by
    apply mul_left_cancel₀ hPc
    change (Nat.card (C.parabolic b J) : ℂ)⁻¹ *
      fp (rawU (t f).val) (rawU (t g).val) =
      (Nu : ℂ) * ((Nat.card (C.parabolic b J) : ℂ)⁻¹ *
        fp (t f).val (t g).val) at hoff0
    exact hoff0.trans (mul_left_comm (Nu : ℂ)
      (Nat.card (C.parabolic b J) : ℂ)⁻¹ _)
  have hadj := CarterGammaLongestAdjunctionR28.longest_extension_adjoint
    C hBN hroot hgeo longest J hJ rho T hT hlin hextreme hgen phi (n0 : G) Xi hext
    A param S alpha hWall q hodd Psi hPsi l hl hmax f (t g)
  rw [extensionPair_value, extensionPair_value] at hadj
  have hpair : fp (t f).val (t g).val = fp f.val (((t ^ 2) g).val) := by
    simpa only [pow_two, Module.End.mul_apply] using mul_left_cancel₀ hPc hadj
  change (pp : ℂ) * fp (rawD f.val) (rawD g.val) = (Nd : ℂ) * fp f.val (((t ^ 2) g).val)
  rw [← hscaled, hoff, hpair, hcountC]
  ring

end Feit.CarterOppositionCanonicalRawPairingR28
