import Feit.CarterOppositeSourceIsometryR25
import Feit.CyclicLiftCorrectedPowerR14

/-! The original opposition operator has an exact raw even-power formula.
The source is the prescribed Xi and the representative is the prescribed n.
Radical exchange and n-commutation are derived, while the full Gamma norm
and its scalar specialization are not assumed or asserted. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterOppositeSourceEvenPowerR27
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14 CarterNegativeBaseR16
open CarterOppositionQuotientR24 CarterOppositionRadicalExchangeR25
open CyclicLiftQuotientR14 CyclicLiftSourceTransportR14
open RadicalSemilinearReturnR13 RadicalAverageProductCompositionR14

private theorem square_commute {M : Type*} [Monoid M] (A B C : M)
    (hA : C * A = B * C) (hB : C * B = A * C) : Commute (C ^ 2) A := by
  change C ^ 2 * A = A * C ^ 2
  calc
    _ = C * (C * A) := by simp only [pow_two, mul_assoc]
    _ = C * (B * C) := congrArg (fun x => C * x) hA
    _ = (C * B) * C := (mul_assoc C B C).symm
    _ = (A * C) * C := congrArg (fun x => x * C) hB
    _ = _ := by simp only [pow_two, mul_assoc]

private theorem even_product {M : Type*} [Monoid M] (A B C : M)
    (hA : C * A = B * C) (hB : C * B = A * C) (m : ℕ) :
    (A * C) ^ (2 * m) = (A * B) ^ m * C ^ (2 * m) := by
  have hc : Commute (A * B) (C ^ 2) :=
    ((square_commute A B C hA hB).mul_right
      (square_commute B A C hB hA)).symm
  have hs : (A * C) ^ 2 = (A * B) * C ^ 2 := by
    calc
      _ = A * ((C * A) * C) := by simp only [pow_two, mul_assoc]
      _ = A * ((B * C) * C) := congrArg (fun x => A * (x * C)) hA
      _ = _ := by simp only [pow_two, mul_assoc]
  calc
    _ = ((A * C) ^ 2) ^ m := pow_mul (A * C) 2 m
    _ = ((A * B) * C ^ 2) ^ m := congrArg (fun x : M => x ^ m) hs
    _ = (A * B) ^ m * (C ^ 2) ^ m := hc.mul_pow m
    _ = _ := congrArg (fun x => (A * B) ^ m * x) (pow_mul C 2 m).symm

section Functions
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
local instance subgroupFintype (U : Subgroup G) : Fintype U := Fintype.ofFinite _

private theorem card_average (U : Subgroup G) :
    (((Nat.card U : ℚ) : ℂ) • average (K := ℂ) (M := V) U) =
      radical (K := ℂ) U := by
  rw [Rat.cast_natCast, average, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_smul]

private theorem radical_right (U : Subgroup G) (g : G) (f : G → V) :
    radical (K := ℂ) U (fun x => f (x * g)) =
      fun x => radical (K := ℂ) U f (x * g) := by
  funext x
  change (∑ u : U, f ((u : G)⁻¹ * x * g)) =
    ∑ u : U, f ((u : G)⁻¹ * (x * g))
  simp only [mul_assoc]

private theorem radical_pair_power_right (U W : Subgroup G) (m : ℕ)
    (g : G) (f : G → V) :
    ((radical (K := ℂ) (V := V) U * radical (K := ℂ) (V := V) W) ^ m) (fun x => f (x * g)) =
      fun x => (((radical (K := ℂ) (V := V) U * radical (K := ℂ) (V := V) W) ^ m) f) (x * g) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ]
    change ((radical (K := ℂ) (V := V) U * radical (K := ℂ) (V := V) W) ^ m)
        (radical (K := ℂ) (V := V) U (radical (K := ℂ) (V := V) W (fun x => f (x * g)))) =
      fun x => (((radical (K := ℂ) (V := V) U * radical (K := ℂ) (V := V) W) ^ m)
        (radical (K := ℂ) (V := V) U (radical (K := ℂ) (V := V) W f))) (x * g)
    simp only [radical_right]
    exact ih (radical (K := ℂ) (V := V) U (radical (K := ℂ) (V := V) W f))
end Functions

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (longest : StandardLongestChoices C) (J : Finset I) (hJ : J ⊆ b.support)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = opposition C longest J)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hpos : LeviSplit (C.levi J) (C.radical b J)) {d : ℕ}
  (Xi : Representation ℂ (carrier F.phi (C.levi J) (n : G)) (Fin d → ℂ))
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) (n : G) l) = rho l)

local notation "L" => C.levi J
local notation "Uplus" => C.radical b J
local notation "Uminus" => C.radical (negativeBase P b) J
local notation "Pplus" => C.parabolic b J
local notation "Pminus" => C.parabolic (negativeBase P b) J
local notation "hneg" => negative_split C longest J hJ hminus hBN hroot n hn hpos
local notation "hnorm" => lift_normalizes_levi C longest J hJ hminus hBN hroot n hn
local notation "alpha" => action F.phi (CyclicLiftGeometryR14.lift F.phi (n : G))
local notation "CP" => Representation.coindV (Subgroup.subtype Pplus) (rho.comp hpos.projection)
local notation "RP" => Representation.coind (Subgroup.subtype Pplus) (rho.comp hpos.projection)
local notation "Aplus" => radical (K := ℂ) (V := Fin d → ℂ) Uplus
local notation "Bminus" => radical (K := ℂ) (V := Fin d → ℂ) Uminus
local notation "Ch" => raw F.phi L (n : G) Xi


include hJ hminus hBN hroot hn in
private theorem positive_parabolic_map : Subgroup.map (alpha).toMonoidHom Pplus = Pminus := by
  simpa only [action_lift] using
    action_positive_parabolic_map C longest J hJ hminus hBN hroot n hn F

include hJ hminus hBN hroot hn in
private theorem positive_radical_mem (x : G) (hx : x ∈ Uplus) : alpha x ∈ Uminus := by
  rw [action_lift]
  rw [← action_positive_radical_map C longest J hJ hminus hBN hroot n hn F]
  exact ⟨x, hx, rfl⟩

local notation "avg" => CyclicLiftCorrectedCarrierR14.averaged
  L Pplus Uplus Pminus Uminus le_sup_left le_sup_right hpos.disjoint hpos.product
  le_sup_left le_sup_right (LeviSplit.disjoint hneg) (LeviSplit.product hneg) rho F.phi (n : G)
  (F.levi_map J) (hnorm) Xi hext
  (positive_parabolic_map C longest J hJ hminus hBN hroot n hn F)
  (positive_radical_mem C longest J hJ hminus hBN hroot n hn F)

local notation "corr" => CyclicLiftCorrectedCarrierR14.corrected
  L Pplus Uplus Pminus Uminus le_sup_left le_sup_right hpos.disjoint hpos.product
  le_sup_left le_sup_right (LeviSplit.disjoint hneg) (LeviSplit.product hneg) rho F.phi (n : G)
  (F.levi_map J) (hnorm) Xi hext
  (positive_parabolic_map C longest J hJ hminus hBN hroot n hn F)
  (positive_radical_mem C longest J hJ hminus hBN hroot n hn F)

def rawAveraged : Module.End ℂ CP := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  letI : (Subgroup.subgroupOf Uminus Pminus).Normal := LeviSplit.normal hneg
  exact avg (Nat.card Uplus : ℚ)

def rawCorrected : Module.End ℂ CP := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  letI : (Subgroup.subgroupOf Uminus Pminus).Normal := LeviSplit.normal hneg
  exact corr (Nat.card Uplus : ℚ)

local notation "J0" => rawAveraged C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext
local notation "K0" => rawCorrected C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext

theorem rawAveraged_value (f : CP) : (J0 f).val = Aplus (Ch f.val) := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  letI : (Subgroup.subgroupOf Uminus Pminus).Normal := LeviSplit.normal hneg
  have h : (J0 f).val =
      (((Nat.card Uplus : ℚ) : ℂ) • average (K := ℂ) (M := Fin d → ℂ) Uplus)
        (Ch f.val) :=
    CyclicLiftCorrectedCarrierR14.averaged_value
      (K := ℂ) (S := G) (V := Fin d → ℂ)
      L Pplus Uplus Pminus Uminus le_sup_left le_sup_right hpos.disjoint hpos.product
      le_sup_left le_sup_right (LeviSplit.disjoint hneg) (LeviSplit.product hneg)
      rho F.phi (n : G) (F.levi_map J) (hnorm) Xi hext
      (positive_parabolic_map C longest J hJ hminus hBN hroot n hn F)
      (positive_radical_mem C longest J hJ hminus hBN hroot n hn F)
      (Nat.card Uplus : ℚ) f
  exact h.trans (LinearMap.congr_fun (card_average (V := Fin d → ℂ) Uplus) (Ch f.val))

include hJ hminus hBN hroot hn in
theorem raw_exchange_positive : Ch * Aplus = Bminus * Ch := by
  have h := RadicalAverageTransportR14.transport_radical
    (alpha) (sourceUnit F.phi L (n : G) Xi).val Uplus
  rw [action_lift, action_positive_radical_map C longest J hJ hminus hBN hroot n hn F] at h
  simpa only [raw, action_lift, Module.End.mul_eq_comp] using h

include hJ hminus hBN hroot hn in
theorem raw_exchange_negative : Ch * Bminus = Aplus * Ch := by
  have h := RadicalAverageTransportR14.transport_radical
    (alpha) (sourceUnit F.phi L (n : G) Xi).val Uminus
  rw [action_lift, action_negative_radical_map C longest J hJ hminus hBN hroot n hn F] at h
  simpa only [raw, action_lift, Module.End.mul_eq_comp] using h

private theorem raw_power_value (m : ℕ) (f : CP) :
    ((J0 ^ m) f).val = ((Aplus * Ch) ^ m) f.val := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  letI : (Subgroup.subgroupOf Uminus Pminus).Normal := LeviSplit.normal hneg
  have h : ((J0 ^ m) f).val =
      (((((Nat.card Uplus : ℚ) : ℂ) • average (K := ℂ) (M := Fin d → ℂ) Uplus).comp Ch) ^ m)
        f.val :=
    CyclicLiftCarrierPowerR14.averaged_pow_value
      (K := ℂ) (S := G) (V := Fin d → ℂ)
      L Pplus Uplus Pminus Uminus le_sup_left le_sup_right hpos.disjoint hpos.product
      le_sup_left le_sup_right (LeviSplit.disjoint hneg) (LeviSplit.product hneg)
      rho F.phi (n : G) (F.levi_map J) (hnorm) Xi hext
      (positive_parabolic_map C longest J hJ hminus hBN hroot n hn F)
      (positive_radical_mem C longest J hJ hminus hBN hroot n hn F)
      (Nat.card Uplus : ℚ) m f
  exact h.trans (congrArg
    (fun T : Module.End ℂ (G → Fin d → ℂ) => ((T.comp Ch) ^ m) f.val)
    (card_average (V := Fin d → ℂ) Uplus))

theorem raw_even_power_value (m : ℕ) (f : CP) :
    ((J0 ^ (2 * m)) f).val = ((Aplus * Bminus) ^ m) ((Ch ^ (2 * m)) f.val) := by
  rw [raw_power_value]
  exact LinearMap.congr_fun (even_product Aplus Bminus Ch
    (raw_exchange_positive C longest J hJ hminus hBN hroot n hn F Xi)
    (raw_exchange_negative C longest J hJ hminus hBN hroot n hn F Xi) m) f.val

theorem raw_square_value (f : CP) :
    ((J0 ^ 2) f).val = (Aplus * Bminus) ((Ch ^ 2) f.val) := by
  simpa only [mul_one, pow_one] using
    raw_even_power_value C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext 1 f

theorem raw_even_source_period (r : ℕ) (hr : Even r)
    (horder : orderOf F.phi = r) (hfix : F.phi (n : G) = n)
    (hpow : (n : G) ^ r ∈ C.levi J) (f : CP) :
    ((J0 ^ r) f).val = ((Aplus * Bminus) ^ (r / 2)) ((RP ((n : G) ^ r) f).val) := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  obtain ⟨m, hm⟩ := hr
  have hrm : r = 2 * m := hm.trans (two_mul m).symm
  have hd : r / 2 = m := by omega
  have h := raw_even_power_value C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext m f
  rw [← hrm] at h
  rw [h, hd]
  apply congrArg (fun v => ((Aplus * Bminus) ^ m) v)
  exact CyclicLiftSourceTransportR14.raw_power F.phi L (n : G) Xi Pplus
    le_sup_left rho (rho.comp hpos.projection) hext
    (fun l => ParabolicLeviProjectionR13.inflate_levi
      Pplus L Uplus le_sup_left le_sup_right hpos.disjoint hpos.product rho l)
    r horder hfix hpow f

theorem rawAveraged_commute (hfix : F.phi (n : G) = n) : Commute J0 (RP (n : G)) := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  letI : (Subgroup.subgroupOf Uminus Pminus).Normal := LeviSplit.normal hneg
  exact CyclicLiftCorrectedPowerR14.averaged_commute
    L Pplus Uplus Pminus Uminus le_sup_left le_sup_right hpos.disjoint hpos.product
    le_sup_left le_sup_right (LeviSplit.disjoint hneg) (LeviSplit.product hneg) rho F.phi (n : G)
    (F.levi_map J) (hnorm) Xi hext
    (positive_parabolic_map C longest J hJ hminus hBN hroot n hn F)
    (positive_radical_mem C longest J hJ hminus hBN hroot n hn F)
    (Nat.card Uplus : ℚ) hfix

theorem corrected_even_source_period (r : ℕ) (hr : Even r)
    (horder : orderOf F.phi = r) (hfix : F.phi (n : G) = n)
    (hpow : (n : G) ^ r ∈ C.levi J) (f : CP) :
    ((K0 ^ r) f).val = ((Aplus * Bminus) ^ (r / 2)) f.val := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  letI : (Subgroup.subgroupOf Uminus Pminus).Normal := LeviSplit.normal hneg
  change (((corr (Nat.card Uplus : ℚ)) ^ r) f).val = _
  rw [CyclicLiftCorrectedPowerR14.corrected_pow
    L Pplus Uplus Pminus Uminus le_sup_left le_sup_right hpos.disjoint hpos.product
    le_sup_left le_sup_right (LeviSplit.disjoint hneg) (LeviSplit.product hneg) rho F.phi (n : G)
    (F.levi_map J) (hnorm) Xi hext
    (positive_parabolic_map C longest J hJ hminus hBN hroot n hn F)
    (positive_radical_mem C longest J hJ hminus hBN hroot n hn F)
    (Nat.card Uplus : ℚ) hfix r]
  funext x
  change ((J0 ^ r) f).val (x * ((n : G) ^ r)⁻¹) = _
  rw [raw_even_source_period C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext
    r hr horder hfix hpow f]
  change ((Aplus * Bminus) ^ (r / 2)) (fun y => f.val (y * (n : G) ^ r))
    (x * ((n : G) ^ r)⁻¹) = _
  rw [radical_pair_power_right]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

end Feit.CarterOppositeSourceEvenPowerR27
