import Feit.CarterOppositionQuotientR24
import Feit.CarterGammaLongestReflectionEnumerationR24
import Feit.CarterOriginalGalleryCoefficientR24

/-! The same maximal Gamma witness yields the off-Gamma factor of literal
opposition. Its sign preservation proves the inverse composition condition
on the actual transported source; no character-fixing hypothesis is used. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOppositionGammaFactorR24
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaWordMinimumR17 CarterGammaWordActionR17 CarterGammaLengthSignR17
open CarterGammaCanonicalReflectionR17 InvolutionWordLengthR17
open CarterRelativeActionR14 CarterOppositionQuotientR24
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17 CarterOffGammaRawReverseR15
open CarterArbitraryMovingThetaR15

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
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)

local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "hs" => simple_square C hBN hroot hgeo longest J rho T hT
local notation "H" => generated s
local notation "A" => actionHom C hBN hroot hgeo longest J rho T hT

include hJ hext hgen in
theorem maximal_reverses (w : H) (hmax : ∀ v : H, length s hs v ≤ length s hs w)
    (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hp : q ∈ positiveRelativeGamma C hgeo longest J rho) :
    A w q ∉ positiveRelativeGamma C hgeo longest J rho := by
  intro hpos
  let r := reflectionElement C hBN hroot hgeo longest J hJ rho T hT hext hgen q hq
  have hm : A w q ∈ relativeGamma C hgeo longest J rho := by
    rw [← actionHom_image C hBN hroot hgeo longest J rho T hT w]
    exact ⟨q, hq, rfl⟩
  have hn : A (w * r) q ∉ positiveRelativeGamma C hgeo longest J rho := by
    rw [map_mul]
    change A w (A r q) ∉ positiveRelativeGamma C hgeo longest J rho
    change A w (action C hBN hroot hgeo longest J rho q hq q) ∉
      positiveRelativeGamma C hgeo longest J rho
    rw [action_neg, map_neg]
    exact fun hneg => CarterGammaPositivePartitionR16.not_both_positive
      C hBN hroot hgeo longest J hJ rho (A w q) hm ⟨hpos, hneg⟩
  have hlt := length_mul_reflection_lt_of_negative C hBN hroot hgeo longest J hJ
    rho T hT hext hgen (w * r) q hq hp hn
  have hsq : r * r = 1 := reflectionElement_square
    C hBN hroot hgeo longest J hJ rho T hT hext hgen q hq
  change length s hs ((w * r) * r) < length s hs (w * r) at hlt
  rw [mul_assoc, hsq, mul_one] at hlt
  exact (not_lt_of_ge (hmax (w * r))) hlt

include hJ hext hgen in
theorem maximal_inverse_reverses (w : H)
    (hmax : ∀ v : H, length s hs v ≤ length s hs w)
    (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hp : q ∈ positiveRelativeGamma C hgeo longest J rho) :
    A w⁻¹ q ∉ positiveRelativeGamma C hgeo longest J rho := by
  intro hpos
  have hm : A w⁻¹ q ∈ relativeGamma C hgeo longest J rho := by
    rw [← actionHom_image C hBN hroot hgeo longest J rho T hT w⁻¹]
    exact ⟨q, hq, rfl⟩
  have hn := maximal_reverses C hBN hroot hgeo longest J hJ rho T hT hext hgen
    w hmax (A w⁻¹ q) hm hpos
  apply hn
  rw [map_inv]
  change (A w) ((A w).symm q) ∈ positiveRelativeGamma C hgeo longest J rho
  simpa only [LinearEquiv.apply_symm_apply] using hp

def offGamma (w : H) : D.W :=
  opposition C (standardLongest C longest) J * (w : D.W)⁻¹

variable (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)

include hJ hminus in
theorem offGamma_imageSimple (w : H) :
    C.imageSimple (offGamma C hBN hroot hgeo longest J rho T hT w) J = J := by
  have hw := (generated_le_invariant C hBN hroot hgeo longest J rho T hT (w⁻¹).property).1
  change C.imageSimple ((w : D.W)⁻¹) J = J at hw
  rw [offGamma, CarterAdditiveGalleryR15.imageSimple_mul, hw]
  exact opposition_imageSimple C (standardLongest C longest) J hJ hminus

include hJ hminus hext hgen in
theorem offGamma_positive (w : H)
    (hmax : ∀ v : H, length s hs v ≤ length s hs w)
    (a : I) (ha : a ∈ Gamma C hgeo longest J rho) (hp : b.IsPos a) :
    b.IsPos (C.act (offGamma C hBN hroot hgeo longest J rho T hT w) a) := by
  let q := relativeRoot C J a
  have hq : q ∈ relativeGamma C hgeo longest J rho := ⟨a, ha, rfl⟩
  have hqp : q ∈ positiveRelativeGamma C hgeo longest J rho := ⟨a, ⟨ha, hp⟩, rfl⟩
  have hn := maximal_inverse_reverses C hBN hroot hgeo longest J hJ rho T hT hext hgen
    w hmax q hq hqp
  have hm : A w⁻¹ q ∈ relativeGamma C hgeo longest J rho := by
    rw [← actionHom_image C hBN hroot hgeo longest J rho T hT w⁻¹]
    exact ⟨q, hq, rfl⟩
  have hneg := (CarterGammaPositivePartitionR16.neg_mem_positive_iff
    C hBN hroot hgeo longest J hJ rho (A w⁻¹ q) hm).mpr hn
  have hrootval : A w⁻¹ q = relativeRoot C J (C.act (w : D.W)⁻¹ a) := by
    have hw := (generated_le_invariant C hBN hroot hgeo longest J rho T hT (w⁻¹).property).1
    change C.imageSimple ((w : D.W)⁻¹) J = J at hw
    exact relativeEquiv_root C J (w : D.W)⁻¹ hw a
  have hvalue : relativeRoot C J
      (C.act (offGamma C hBN hroot hgeo longest J rho T hT w) a) = -A w⁻¹ q := by
    have hm' : C.act (offGamma C hBN hroot hgeo longest J rho T hT w) a =
        C.act (opposition C (standardLongest C longest) J) (C.act (w : D.W)⁻¹ a) := by
      simp only [offGamma, RootCoordinates.act, map_mul, Equiv.Perm.mul_apply]
    rw [hm', opposition_relativeRoot C (standardLongest C longest) J hJ hminus, hrootval]
  exact CarterRelativePositiveSignsR15.isPos_of_mem_positiveRelativeGamma
    C hgeo longest J hJ rho _ (hvalue.symm ▸ hneg)

include hJ hminus hext hgen in
theorem transported_inverse_positive (w : H)
    (hmax : ∀ v : H, length s hs v ≤ length s hs w)
    (m : D.N) (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m =
      offGamma C hBN hroot hgeo longest J rho T hT w)
    (beta : I) (hb : beta ∈ Gamma C hgeo longest J
      (transportedRho C J J (m : G) (inverse_levi_mem C hBN hroot J J
        (offGamma C hBN hroot hgeo longest J rho T hT w)
        (offGamma_imageSimple C hBN hroot hgeo longest J hJ rho T hT hminus w) m hm) rho))
    (hp : b.IsPos beta) :
    b.IsPos (C.act (offGamma C hBN hroot hgeo longest J rho T hT w)⁻¹ beta) := by
  let u := offGamma C hBN hroot hgeo longest J rho T hT w
  have hu := offGamma_imageSimple C hBN hroot hgeo longest J hJ rho T hT hminus w
  have hc : C.act u (C.act u⁻¹ beta) = beta := by simp [RootCoordinates.act]
  have ha : C.act u⁻¹ beta ∈ Gamma C hgeo longest J rho := by
    apply (CarterOriginalWordNormalizationR15.Gamma_lift_iff
      C hBN hroot hgeo longest J J u hu m hm rho (C.act u⁻¹ beta)).mp
    simpa only [hc] using hb
  apply (CarterAdaptedBaseFromFactorizationR17.sign_iff_of_positive
    C hBN hroot hgeo longest J J hJ hJ rho u hu
    (offGamma_positive C hBN hroot hgeo longest J hJ rho T hT hext hgen hminus w hmax)
    (C.act u⁻¹ beta) ha).mp
  simpa only [hc] using hp

variable (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
local notation "cs" => CarterGammaCoxeterSystemR18.system
  C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen

include hminus in
theorem exists_enumerated_factor : ∃ word : List T,
    (cs).IsReduced word ∧ ((cs).rightInvSeq word).Nodup ∧
      (∀ t : H, t ∈ (cs).rightInvSeq word ↔ (cs).IsReflection t) ∧
      (∀ v : H, length s hs v ≤ length s hs (wordElement s word)) ∧
      ∀ a ∈ Gamma C hgeo longest J rho, b.IsPos a →
        b.IsPos (C.act (offGamma C hBN hroot hgeo longest J rho T hT
          (wordElement s word)) a) := by
  obtain ⟨word, hred, hmax, hnodup, hmem⟩ :=
    CarterGammaLongestReflectionEnumerationR24.exists_longest_reflection_word
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
  have hm : ∀ v : H, length s hs v ≤ length s hs (wordElement s word) := by
    intro v
    have hh := hmax v
    rw [← hred.eq] at hh
    simpa only [CarterGammaCoxeterWordsR18.system_wordProd,
      CarterGammaCoxeterWordsR18.system_length] using hh
  exact ⟨word, hred, hnodup, hmem, hm,
    offGamma_positive C hBN hroot hgeo longest J hJ rho T hT hext hgen
      hminus (wordElement s word) hm⟩

end Feit.CarterOppositionGammaFactorR24
