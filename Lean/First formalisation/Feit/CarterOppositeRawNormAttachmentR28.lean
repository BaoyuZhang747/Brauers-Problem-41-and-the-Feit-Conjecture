import Feit.CarterOppositionCanonicalRawPairingR28
import Feit.CoinducedRadicalFieldR13
import Feit.FiniteRepresentationHermitianFormR25
import Feit.CarterOppositionFullRadicalR28
import Feit.CyclicLiftCorrectedCarrierR14

/-! Literal A/B attachment on the original induced space.
The finite pairing uses the existing positive Xi form. Only its finite sum
over G is needed to separate vectors; no new invariant form is chosen. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterOppositeRawNormAttachmentR28
open FiniteFunctionHermitianAverageR25 FiniteRepresentationHermitianFormR25
open RadicalSemilinearReturnR13 RadicalAverageProductCompositionR14
open RadicalAverageTranslationR14 CarterReducedRawValueR25

section Pairing
variable {G L : Type*} [Group G] [Fintype G] [Group L] [Fintype L] {d : ℕ}
  (Xi : Representation ℂ L (Fin d → ℂ))

private theorem finitePair_self_zero (f : G → Fin d → ℂ)
    (hf : finitePair (fun a => Xi a) f f = 0) : f = 0 := by
  have hdiag : finitePair (fun a => Xi a) f f =
      ((∑ x : G, energy Xi (f x) : ℝ) : ℂ) := by
    change (∑ x : G, form Xi (f x) (f x)) = _
    simp only [form_diagonal]
    change (∑ x : G, Complex.ofRealHom (energy Xi (f x))) =
      Complex.ofRealHom (∑ x : G, energy Xi (f x))
    exact (map_sum Complex.ofRealHom _ _).symm
  have hz : ∑ x : G, energy Xi (f x) = 0 := by
    apply Complex.ofReal_injective
    exact hdiag.symm.trans hf
  by_contra hne
  have hex : ∃ x : G, f x ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨x, hx⟩ := hex
  have hp : 0 < ∑ y : G, energy Xi (f y) :=
    Finset.sum_pos' (fun y _ => energy_nonneg Xi (f y))
      ⟨x, Finset.mem_univ _, energy_pos Xi (f x) hx⟩
  exact (ne_of_gt hp) hz

private theorem finitePair_submodule_separates
    (V : Submodule ℂ (G → Fin d → ℂ)) (f g : V)
    (h : ∀ v : V, finitePair (fun a => Xi a) v.val f.val =
      finitePair (fun a => Xi a) v.val g.val) : f = g := by
  have hh := h (f - g)
  have hz : finitePair (fun a => Xi a) (f - g).val (f - g).val = 0 := by
    change finitePair (fun a => Xi a) (f - g).val (f.val - g.val) = 0
    have hs : finitePair (fun a => Xi a) (f - g).val (f.val - g.val) =
        finitePair (fun a => Xi a) (f - g).val f.val -
          finitePair (fun a => Xi a) (f - g).val g.val := by
      simp only [finitePair, valuePair, Pi.sub_apply, map_sub, mul_sub,
        Finset.sum_sub_distrib]
    rw [hs, hh, sub_self]
  have hv := finitePair_self_zero Xi (f - g).val hz
  apply sub_eq_zero.mp
  exact Subtype.ext hv

private theorem radical_adjoint (U : Subgroup G) (f g : G → Fin d → ℂ) :
    finitePair (fun a => Xi a) (radical (K := ℂ) U f) g =
      finitePair (fun a => Xi a) f (radical (K := ℂ) U g) := by
  have hh := average_adjoint (fun a => Xi a) U f g
  simp only [average, LinearMap.smul_apply, finitePair_smul_left,
    finitePair_smul_right, map_inv₀, map_natCast] at hh
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) hh

private theorem radical_fixed (U : Subgroup G) (f : G → Fin d → ℂ)
    (hf : ∀ u : U, ∀ x, f ((u : G) * x) = f x) :
    radical (K := ℂ) U f = (Nat.card U : ℂ) • f := by
  have hc : (Nat.card U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hh := RadicalThetaReductionR14.average_fixed (K := ℂ) U f hf hc
  have hs := congrArg (fun v : G → Fin d → ℂ => (Nat.card U : ℂ) • v) hh
  simpa only [average, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hc,
    one_smul] using hs

private theorem rawSum_translate (U W : Subgroup G) (n : G)
    (hW : W.map (MulAut.conj n).toMonoidHom = U) (f : G → Fin d → ℂ) :
    rawSum U n f = translate (K := ℂ) n (radical (K := ℂ) W f) := by
  have hc : (Nat.card U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hh := LinearMap.congr_fun (translate_radical (K := ℂ) (M := Fin d → ℂ) n W) f
  rw [hW] at hh
  rw [rawSum_eq_card_smul_theta, LinearMap.smul_apply]
  change (Nat.card U : ℂ) • ((Nat.card U : ℂ)⁻¹ •
    radical (K := ℂ) U (translate n f)) = _
  rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  exact hh.symm

private theorem raw_pairing_eq_radical_pair (U W : Subgroup G) (n : G)
    (hW : W.map (MulAut.conj n).toMonoidHom = U)
    (hcard : Nat.card U = Nat.card W) (f g : G → Fin d → ℂ)
    (hf : ∀ u : U, ∀ x, f ((u : G) * x) = f x) :
    finitePair (fun a => Xi a) (rawSum U n f) (rawSum U n g) =
      finitePair (fun a => Xi a) f (radical (K := ℂ) U (radical (K := ℂ) W g)) := by
  rw [rawSum_translate U W n hW, rawSum_translate U W n hW,
    translate_adjoint]
  have htrans : translate (K := ℂ) n⁻¹ (translate (K := ℂ) n (radical (K := ℂ) W g)) =
      radical (K := ℂ) W g := by
    funext x
    simp only [translate_apply, inv_inv, inv_mul_cancel_left]
  rw [htrans, radical_adjoint]
  have hs := radical_fixed W (radical (K := ℂ) W g)
    (CoinducedRadicalFieldR13.sum_radical_invariant W g)
  rw [hs, finitePair_smul_right]
  have huadj : finitePair (fun a => Xi a) f
      (radical (K := ℂ) U (radical (K := ℂ) W g)) =
      (Nat.card U : ℂ) * finitePair (fun a => Xi a) f (radical (K := ℂ) W g) := by
    rw [← radical_adjoint Xi U f (radical (K := ℂ) W g),
      radical_fixed U f hf, finitePair_smul_left, map_natCast]
  rw [huadj, hcard]
end Pairing

open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOppositionQuotientR24 CarterOppositionRadicalExchangeR25
open CarterNegativeBaseR16 CyclicLiftQuotientR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (longest : StandardLongestChoices C) (J : Finset I) (hJ : J ⊆ b.support)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = opposition C longest J)
  (geom : StandardLeviSplits C) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

local notation "L" => C.levi J
local notation "Uplus" => C.radical b J
local notation "Uminus" => C.radical (negativeBase P b) J
local notation "Pplus" => C.parabolic b J
local notation "Pminus" => C.parabolic (negativeBase P b) J
local notation "hp" => geom.full J hJ
local notation "hm" => negative_split C longest J hJ hminus hBN hroot n hn hp
local notation "CP" => standardInducedSpace C geom J hJ rho

/-- The literal original A*B, using the existing positive and negative return
maps at their actual radical cardinalities. No norm is assumed. -/
def rawAB : Module.End ℂ CP := by
  letI : ((Uplus).subgroupOf Pplus).Normal := (hp).normal
  letI : ((Uminus).subgroupOf Pminus).Normal := (hm).normal
  let A := CyclicLiftCorrectedCarrierR14.returnAverage
    L Pplus Uplus Pminus Uminus le_sup_left le_sup_right (hp).disjoint (hp).product
    le_sup_left le_sup_right (hm).disjoint (hm).product rho (Nat.card Uplus : ℚ)
  let B := CyclicLiftCorrectedCarrierR14.returnAverage
    L Pminus Uminus Pplus Uplus le_sup_left le_sup_right (hm).disjoint (hm).product
    le_sup_left le_sup_right (hp).disjoint (hp).product rho (Nat.card Uminus : ℚ)
  exact A.toLinearMap.comp B.toLinearMap

local notation "AB" => rawAB C longest J hJ hminus hBN hroot n hn geom rho

theorem rawAB_value (f : CP) : (AB f).val =
    radical (K := ℂ) Uplus (radical (K := ℂ) Uminus f.val) := by
  change ((Nat.card Uplus : ℚ) : ℂ) • average (K := ℂ) Uplus
    (((Nat.card Uminus : ℚ) : ℂ) • average (K := ℂ) Uminus f.val) = _
  have hU : (Nat.card Uplus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hW : (Nat.card Uminus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [Rat.cast_natCast, average, LinearMap.smul_apply, smul_smul,
    mul_inv_cancel₀ hU, mul_inv_cancel₀ hW, one_smul]

variable (phi : MulAut G)
  (Xi : Representation ℂ (carrier phi (C.levi J) (n : G)) (Fin d → ℂ))

local instance carrierFintype : Fintype (carrier phi (C.levi J) (n : G)) := Fintype.ofFinite _
local notation "fp" => finitePair (G := G) (S := carrier phi (C.levi J) (n : G)) (fun a => Xi a)
local notation "rawD" => rawSum (V := Fin d → ℂ)
  (C.reducedU J (opposition C longest J)) (n : G)

set_option Elab.async false

/-- The prescribed opposition raw pairing equals the original A/B pairing. -/
theorem opposition_pairing_eq_AB (hproduct : ReducedWordProduct C) (f g : CP) :
    fp (rawD f.val) (rawD g.val) = fp f.val (AB g).val := by
  have hW : (Uminus).map (MulAut.conj (n : G)).toMonoidHom = Uplus :=
    negative_radical_conjugate C longest J hJ hminus hBN hroot n hn
  have hcard : Nat.card Uplus = Nat.card Uminus := by
    rw [← hW]
    exact card_conjugate (n : G) Uminus
  rw [CarterOppositionFullRadicalR28.reducedU_eq_radical C longest J hJ hminus hproduct,
    rawAB_value]
  exact raw_pairing_eq_radical_pair Xi Uplus Uminus (n : G) hW hcard f.val g.val
    (CarterOriginalAveragesR15.original_coind_left_invariant C geom J hJ rho f)

#check opposition_pairing_eq_AB

/-- Transfer of an already PROVED raw-pairing equality to the SAME literal
AB operator. The pairing equality is an ordinary derived-result argument,
not a cited background input. The original norm caller must supply it from
opposition_raw_pairing on the same data before any manuscript credit. -/
theorem operator_eq_of_raw_pairing (hproduct : ReducedWordProduct C)
    (paramProd index : ℂ) (t : Module.End ℂ CP)
    (hRaw : ∀ f g : CP, paramProd * fp (rawD f.val) (rawD g.val) =
      index * fp f.val (t g).val) : paramProd • AB = index • t := by
  apply LinearMap.ext
  intro g
  apply finitePair_submodule_separates Xi (standardInducedSpace C geom J hJ rho)
  intro f
  change fp f.val (paramProd • (AB g).val) = fp f.val (index • (t g).val)
  rw [finitePair_smul_right, finitePair_smul_right]
  have hh := hRaw f g
  rw [opposition_pairing_eq_AB C longest J hJ hminus hBN hroot n hn geom rho phi Xi
    hproduct f g] at hh
  exact hh

#check operator_eq_of_raw_pairing

end Feit.CarterOppositeRawNormAttachmentR28
