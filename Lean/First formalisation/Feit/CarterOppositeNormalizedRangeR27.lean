import Feit.CarterOppositeSourceEvenPowerR27
import Feit.CommutantRangeExtensionR18
import Feit.CyclicLiftCharacterReturnR15

/-! Normalize the prescribed opposite operator on one literal invariant range.
Its period is derived from the raw even-power identity and the norm on this
range. The range, source extension, representative and response line are fixed.
Range stability, the scalar norm and response fixedness of e remain distinct. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOppositeNormalizedRangeR27
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14 CarterNegativeBaseR16
open CarterOppositionQuotientR24 CarterOppositionRadicalExchangeR25
open CyclicLiftQuotientR14 CyclicLiftSourceTransportR14
open RadicalSemilinearReturnR13 CarterOppositeSourceEvenPowerR27

private theorem power_on_vector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (c : ℂ) (x : V) (hx : T x = c • x) (m : ℕ) :
    (T ^ m) x = c ^ m • x := by
  induction m with
  | zero => simp only [pow_zero, Module.End.one_apply, one_smul]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, hx, smul_smul, pow_succ]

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
local notation "CP" => Representation.coindV (Subgroup.subtype Pplus) (rho.comp hpos.projection)
local notation "RP" => Representation.coind (Subgroup.subtype Pplus) (rho.comp hpos.projection)
local notation "K0" => rawCorrected C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext
local notation "AB" => radical (K := ℂ) (V := Fin d → ℂ) Uplus *
  radical (K := ℂ) (V := Fin d → ℂ) Uminus

variable (e : Representation.IntertwiningMap
    (Representation.coind (Subgroup.subtype (C.parabolic b J)) (rho.comp hpos.projection))
    (Representation.coind (Subgroup.subtype (C.parabolic b J)) (rho.comp hpos.projection)))
  (hstable : ∀ f : Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (rho.comp hpos.projection), f ∈ LinearMap.range e.toLinearMap →
    rawCorrected C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext f ∈
      LinearMap.range e.toLinearMap)
  (s : ℚ)

def restricted : Module.End ℂ (LinearMap.range e.toLinearMap) := LinearMap.restrict K0 hstable

def normalized : Module.End ℂ (LinearMap.range e.toLinearMap) :=
  (s : ℂ)⁻¹ • restricted C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext e hstable

local notation "Krange" => restricted C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext e hstable
local notation "Nrange" => normalized C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext e hstable s

theorem normalized_value (x : LinearMap.range e.toLinearMap) :
    (Nrange x).val = (s : ℂ)⁻¹ • K0 x.val := rfl

private theorem restricted_power_value (m : ℕ) (x : LinearMap.range e.toLinearMap) :
    ((Krange ^ m) x).val = (K0 ^ m) x.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    change K0 (((Krange ^ m) x).val) = _
    rw [ih]
    rw [pow_succ', Module.End.mul_apply]

variable (r : ℕ) (hr : Even r) (horder : orderOf F.phi = r)
  (hfix : F.phi (n : G) = n) (hpow : (n : G) ^ r ∈ C.levi J)
  (hs : s ≠ 0)
  (hscalar : ∀ x : LinearMap.range e.toLinearMap,
    (radical (K := ℂ) (V := Fin d → ℂ) (C.radical b J) *
      radical (K := ℂ) (V := Fin d → ℂ) (C.radical (negativeBase P b) J)) x.val.val =
        (s : ℂ) ^ 2 • x.val.val)

include hr horder hfix hpow hs hscalar in
theorem normalized_period : Nrange ^ r = 1 := by
  have hsc : (s : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hs
  have hr2 : 2 * (r / 2) = r := by
    obtain ⟨m, hm⟩ := hr
    omega
  apply LinearMap.ext
  intro x
  rw [normalized, smul_pow, LinearMap.smul_apply]
  apply Subtype.ext
  change ((s : ℂ)⁻¹) ^ r • ((Krange ^ r) x).val = x.val
  rw [restricted_power_value]
  apply Subtype.ext
  change ((s : ℂ)⁻¹) ^ r • ((K0 ^ r) x.val).val = x.val.val
  rw [corrected_even_source_period C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext
    r hr horder hfix hpow x.val]
  rw [power_on_vector AB ((s : ℂ) ^ 2) x.val.val (hscalar x) (r / 2), smul_smul,
    ← pow_mul, hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero r hsc), one_smul]

def normalizedUnit : (Module.End ℂ (LinearMap.range e.toLinearMap))ˣ :=
  Units.ofPowEqOne Nrange r
    (normalized_period C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext e hstable s
      r hr horder hfix hpow hs hscalar)
    (by rw [← horder]; exact (orderOf_pos F.phi).ne')

local notation "Urange" => normalizedUnit C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext
  e hstable s r hr horder hfix hpow hs hscalar

theorem normalizedUnit_value : (Urange).val = Nrange := rfl

theorem normalizedUnit_period : Urange ^ orderOf F.phi = 1 := by
  have h : Urange ^ r = 1 := Units.pow_ofPowEqOne _ _
  exact (congrArg (fun m : ℕ => Urange ^ m) horder).trans h

private theorem raw_covariance (g : G) (f : CP) : K0 (RP g f) = RP (F.phi g) (K0 f) := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  letI : (Subgroup.subgroupOf Uminus Pminus).Normal := LeviSplit.normal hneg
  exact CyclicLiftCorrectedCarrierR14.corrected_right
    L Pplus Uplus Pminus Uminus le_sup_left le_sup_right hpos.disjoint hpos.product
    le_sup_left le_sup_right (LeviSplit.disjoint hneg) (LeviSplit.product hneg)
    rho F.phi (n : G) (F.levi_map J) (hnorm) Xi hext
    (by simpa only [action_lift] using
      action_positive_parabolic_map C longest J hJ hminus hBN hroot n hn F)
    (by
      intro x hx
      rw [action_lift, ← action_positive_radical_map C longest J hJ hminus hBN hroot n hn F]
      exact ⟨x, hx, rfl⟩)
    (Nat.card Uplus : ℚ) g f

theorem normalizedUnit_covariance (g : G) :
    let R : Representation ℂ G (LinearMap.range e.toLinearMap) := e.range.toRepresentation
    (Urange).val * R g * (Urange).inv = R (F.phi g) := by
  let R : Representation ℂ G (LinearMap.range e.toLinearMap) := e.range.toRepresentation
  change (Urange).val * R g * (Urange).inv = R (F.phi g)
  have h : (Urange).val * R g = R (F.phi g) * (Urange).val := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (s : ℂ)⁻¹ • K0 (RP g x.val) = RP (F.phi g) ((s : ℂ)⁻¹ • K0 x.val)
    rw [raw_covariance C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext g x.val,
      map_smul]
  calc
    _ = (R (F.phi g) * (Urange).val) * (Urange).inv :=
      congrArg (fun T => T * (Urange).inv) h
    _ = _ := by rw [mul_assoc, Units.val_inv Urange, mul_one]

def extension : Representation ℂ (CyclicAutomorphismAmbient.Ambient F.phi)
    (LinearMap.range e.toLinearMap) :=
  CyclicAutomorphismRepresentationR14.representation (K := ℂ) (V := LinearMap.range e.toLinearMap) F.phi (e.range.toRepresentation : Representation ℂ G (LinearMap.range e.toLinearMap)) Urange
    (normalizedUnit_covariance C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext
      e hstable s r hr horder hfix hpow hs hscalar)
    (normalizedUnit_period C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext
      e hstable s r hr horder hfix hpow hs hscalar)

local notation "E" => extension C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext
  e hstable s r hr horder hfix hpow hs hscalar

theorem extension_inl (g : G) : E (SemidirectProduct.inl g) = (e.range.toRepresentation : Representation ℂ G (LinearMap.range e.toLinearMap)) g :=
  CyclicAutomorphismRepresentationR14.representation_inl (K := ℂ) (V := LinearMap.range e.toLinearMap) _ _ _ _ _ g

theorem extension_generator_value (x : LinearMap.range e.toLinearMap) :
    (E (CyclicAutomorphismRepresentationR14.generatorElement F.phi) x).val =
      (s : ℂ)⁻¹ • K0 x.val := by
  have hg : E (CyclicAutomorphismRepresentationR14.generatorElement F.phi) = (Urange).val :=
    @CyclicAutomorphismRepresentationR14.representation_generator
      ℂ G (LinearMap.range e.toLinearMap) inferInstance inferInstance
      (Submodule.addCommGroup (R := ℂ) (M := CP) (LinearMap.range e.toLinearMap))
      (Submodule.module (LinearMap.range e.toLinearMap)) F.phi
      (e.range.toRepresentation : Representation ℂ G (LinearMap.range e.toLinearMap)) Urange
      (normalizedUnit_covariance C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext
        e hstable s r hr horder hfix hpow hs hscalar)
      (normalizedUnit_period C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext
        e hstable s r hr horder hfix hpow hs hscalar)
  exact congrArg (fun y : LinearMap.range e.toLinearMap => (y : CP))
    (LinearMap.congr_fun hg x)

section Response
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable
  (nu : letI := lowerNormal F.phi (C.levi J) (n : G) (F.levi_map J) (lift_normalizes_levi C longest J hJ hminus hBN hroot n hn)
    carrier F.phi (C.levi J) (n : G) ⧸
      (CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
        (carrier F.phi (C.levi J) (n : G)) →* ℂˣ)
  (gamma : ℂ ≃+* ℂ) (A : (Fin d → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma] (Fin d → ℂ))
  (hXi : letI := lowerNormal F.phi (C.levi J) (n : G) (F.levi_map J) (lift_normalizes_levi C longest J hJ hminus hBN hroot n hn)
    ∀ h : carrier F.phi (C.levi J) (n : G), ∀ v,
      A (Xi h v) = (nu (QuotientGroup.mk'
        ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
          (carrier F.phi (C.levi J) (n : G))) h) : ℂ) • Xi h (A v))

def sourceReturn : CP ≃ₛₗ[RingHomClass.toRingHom gamma] CP := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  exact CyclicLiftCarrierCoefficientReturnR14.coefficientEquiv
    F.phi L (n : G) (F.levi_map J) (hnorm) Xi rho hext nu gamma A hXi
    Pplus Uplus le_sup_left le_sup_right hpos.disjoint hpos.product

local notation "AC" => sourceReturn C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext nu gamma A hXi

theorem sourceReturn_value (f : CP) :
    (AC f).val = CoinducedSemilinearReturnR13.pointwise gamma A f.val := rfl

def rangeReturn (hE : ∀ f : CP, e.toLinearMap (AC f) = AC (e.toLinearMap f)) :
    LinearMap.range e.toLinearMap ≃ₛₗ[RingHomClass.toRingHom gamma] LinearMap.range e.toLinearMap :=
  SemilinearRangeRestrictionR2.restrictEquiv e.toLinearMap gamma AC hE

theorem extension_source_return
    (hE : ∀ f : CP, e.toLinearMap (AC f) = AC (e.toLinearMap f))
    (a : CyclicAutomorphismAmbient.Ambient F.phi) (x : LinearMap.range e.toLinearMap) :
    letI := lowerNormal F.phi L (n : G) (F.levi_map J) (hnorm)
    let S := rangeReturn C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext e nu gamma A hXi hE
    S (E a x) =
      (transportedLine F.phi L (n : G) (F.levi_map J) (hnorm)
        r horder hfix hpow nu (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : ℂ) •
        E a (S x) := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  letI : (Subgroup.subgroupOf Uminus Pminus).Normal := LeviSplit.normal hneg
  letI := lowerNormal F.phi L (n : G) (F.levi_map J) (hnorm)
  let S := rangeReturn C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext e nu gamma A hXi hE
  let R : Representation ℂ G (LinearMap.range e.toLinearMap) := e.range.toRepresentation
  have hnormal : ∀ g (y : LinearMap.range e.toLinearMap), S (R g y) = R g (S y) := by
    intro g y
    apply Subtype.ext
    exact CyclicLiftCarrierCoefficientReturnR14.coefficientEquiv_right
      F.phi L (n : G) (F.levi_map J) (hnorm) Xi rho hext nu gamma A hXi
      Pplus Uplus le_sup_left le_sup_right hpos.disjoint hpos.product g y.val
  have hgenerator : ∀ y : LinearMap.range e.toLinearMap,
      S ((Urange).val y) =
        (transportedLine F.phi L (n : G) (F.levi_map J) (hnorm) r horder hfix hpow nu
          (CyclicAutomorphismAmbient.generator F.phi) : ℂ) • (Urange).val (S y) := by
    intro y
    apply Subtype.ext
    change AC ((s : ℂ)⁻¹ • K0 y.val) = _
    have hc : (RingHomClass.toRingHom gamma) ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by
      change gamma ((s : ℂ)⁻¹) = (s : ℂ)⁻¹
      rw [map_inv₀, map_ratCast]
    have hraw := CyclicLiftCarrierCoefficientReturnR14.corrected_return
      F.phi L (n : G) (F.levi_map J) (hnorm) Xi rho hext nu gamma A hXi
      Pplus Uplus le_sup_left le_sup_right hpos.disjoint hpos.product
      Pminus Uminus le_sup_left le_sup_right (LeviSplit.disjoint hneg) (LeviSplit.product hneg)
      (by simpa only [action_lift] using
        action_positive_parabolic_map C longest J hJ hminus hBN hroot n hn F)
      (by
        intro z hz
        rw [action_lift, ← action_positive_radical_map C longest J hJ hminus hBN hroot n hn F]
        exact ⟨z, hz, rfl⟩)
      (Nat.card Uplus : ℚ) r horder hfix hpow y.val
    change AC (K0 y.val) = _ at hraw
    calc
      AC ((s : ℂ)⁻¹ • K0 y.val) =
          (RingHomClass.toRingHom gamma) ((s : ℂ)⁻¹) • AC (K0 y.val) :=
        map_smulₛₗ AC _ _
      _ = (s : ℂ)⁻¹ • AC (K0 y.val) :=
        congrArg (fun z : ℂ => z • AC (K0 y.val)) hc
      _ = (s : ℂ)⁻¹ •
          ((transportedLine F.phi L (n : G) (F.levi_map J) (hnorm) r horder hfix hpow nu
            (CyclicAutomorphismAmbient.generator F.phi) : ℂ) • K0 (AC y.val)) :=
        congrArg (fun v : CP => (s : ℂ)⁻¹ • v) hraw
      _ = _ := smul_comm _ _ _
  exact @CyclicAutomorphismRepresentationR14.representation_semilinear_return
    ℂ G (LinearMap.range e.toLinearMap) inferInstance inferInstance
    (Submodule.addCommGroup (R := ℂ) (M := CP) (LinearMap.range e.toLinearMap))
    (Submodule.module (LinearMap.range e.toLinearMap)) F.phi R Urange
    (normalizedUnit_covariance C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext
      e hstable s r hr horder hfix hpow hs hscalar)
    (normalizedUnit_period C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext
      e hstable s r hr horder hfix hpow hs hscalar)
    gamma S (transportedLine F.phi L (n : G) (F.levi_map J) (hnorm) r horder hfix hpow nu)
    hnormal hgenerator a x
end Response
end Feit.CarterOppositeNormalizedRangeR27
