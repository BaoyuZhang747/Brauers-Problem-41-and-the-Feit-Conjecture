import Feit.E6ZeroCyclicLabelsR53
import Feit.UniqueSelectedIrrR2
import Feit.CyclotomicConjugation
import Mathlib.GroupTheory.Exponent

/-! The original ordered 012/021 character inputs, on ONE canonical Jordan
family. The connected-centre interpretation, common exponent, rational type-A
unipotent dictionary, rational inverter, and positive paired isogenies are
explicit application data. SV coefficient covariance and source33 ordinary
inverse-pullback covariance refer to this same family. Cubic field and actual
graph/field-generator actions are deductions, then transported through the
same surjective inflation map. No faithful-centre argument is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedJordanInputsR57
open E6ZeroCyclicLabelsR53

abbrev Gamma := cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure

variable {U : Type*} [Group U] [Finite U]
  (unipotent : Triple 3 → Irr U) (hinjective : Function.Injective unipotent)
  (hrational : ∀ i, (unipotent i).field ≤ ⊥)
  (hU : BrauerRealisationInput U)
  (coefficientLabel : Gamma → Triple 3 → Triple 3)
  (hlabel : ∀ sigma i, Irr.galoisConjugate hU sigma (unipotent i) =
    unipotent (coefficientLabel sigma i))

include hinjective hrational hlabel in
theorem coefficient_label_fixed (sigma : Gamma) (i : Triple 3) :
    coefficientLabel sigma i = i := by
  apply hinjective
  rw [← hlabel sigma i]
  apply (Irr.galoisConjugate_eq_self_iff hU sigma (unipotent i)).mpr
  intro z hz
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp (hrational i hz)
  have he : z = algebraMap ℚ cyclotomicClosure q := Subtype.ext hq.symm
  rw [he]
  exact sigma.commutes q

variable {T D : Type*} [Group T] [Finite T] [Group D]
  (s : D) (hs : orderOf s = 3)
  (hcommon : Monoid.exponent D = Monoid.exponent T)
  (J : D → Triple 3 → Irr T) (hT : BrauerRealisationInput T)
  (exponent : Gamma → ℕ)
  (hcoprime : ∀ sigma, Nat.Coprime (exponent sigma) (Monoid.exponent T))
  (hroot : ∀ sigma (z : cyclotomicClosure), z ^ Monoid.exponent T = 1 →
    sigma z = z ^ exponent sigma)
  (hSV : ∀ sigma r, Nat.Coprime r (Monoid.exponent T) →
    (∀ z : cyclotomicClosure, z ^ Monoid.exponent T = 1 → sigma z = z ^ r) →
    ∀ i, Irr.galoisConjugate hT sigma (J s i) = J (s ^ r) (coefficientLabel sigma i))
  (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta 3)

include hs hcommon hroot hzeta in
private theorem cubic_root_power (sigma : Gamma) :
    sigma zeta = zeta ^ exponent sigma := by
  have hd : 3 ∣ Monoid.exponent T := by
    rw [← hcommon, ← hs]
    exact Monoid.order_dvd_exponent s
  obtain ⟨k, hk⟩ := hd
  apply hroot sigma
  rw [hk, pow_mul, hzeta.pow_eq_one, one_pow]

include hs in
private theorem parameter_residue (r n : ℕ) (hn : r % 3 = n) :
    s ^ r = s ^ n := by
  exact (pow_mod_orderOf s r).symm.trans (by rw [hs, hn])

include hinjective hrational hlabel hs hcommon hcoprime hroot hSV hzeta in
theorem cubic_field_bound (i : Triple 3) : (J s i).field ≤ cyclotomicField 3 := by
  letI : FiniteDimensional ℚ (cyclotomicField 3) := cyclotomicField_finiteDimensional 3
  have hK := cyclotomicField_le_closure (show 0 < 3 by decide)
  apply (Irr.field_le_iff_galois_fixed_numberField_r2 hT (J s i)
    (cyclotomicField 3) hK).mpr
  intro sigma
  have hzK : (zeta : ℂ) ∈ cyclotomicField 3 := mem_cyclotomicField_of_pow_eq_one
    (by simpa only [IntermediateField.coe_pow, OneMemClass.coe_one] using
      congrArg (fun z : cyclotomicClosure => (z : ℂ)) hzeta.pow_eq_one)
  have hfix : sigma.val zeta = zeta :=
    (IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property zeta
      ((IntermediateField.mem_restrict hK zeta).mpr hzK)
  have hp : zeta ^ exponent sigma.val = zeta ^ 1 :=
    (cubic_root_power s hs hcommon exponent hroot zeta hzeta sigma.val).symm.trans
      (hfix.trans (pow_one zeta).symm)
  rw [pow_eq_pow_mod (exponent sigma.val) hzeta.pow_eq_one,
    pow_eq_pow_mod 1 hzeta.pow_eq_one] at hp
  have hr : exponent sigma.val % 3 = 1 :=
    hzeta.pow_inj (Nat.mod_lt _ (by decide)) (by decide) hp
  have hlabel0 : coefficientLabel sigma.val i = i :=
    coefficient_label_fixed unipotent hinjective hrational hU coefficientLabel hlabel sigma.val i
  have hs0 : s ^ exponent sigma.val = s :=
    (parameter_residue s hs _ 1 hr).trans (pow_one s)
  exact (hSV sigma.val (exponent sigma.val) (hcoprime sigma.val) (hroot sigma.val) i).trans
    ((congrArg (J (s ^ exponent sigma.val)) hlabel0).trans
      (congrArg (fun t => J t i) hs0))

variable (dualTorus : Subgroup D) (hsTorus : s ∈ dualTorus)
  (conjugationLabel : D → D → Triple 3 → Triple 3)
  (hconjugation : ∀ t w, s ∈ dualTorus → w ∈ Subgroup.normalizer (dualTorus : Set D) →
    w * s * w⁻¹ = t → ∀ i,
    J t (conjugationLabel t w i) = J s i)
  (v : D) (hvTorus : v ∈ Subgroup.normalizer (dualTorus : Set D))
  (hvs : v * s * v⁻¹ = s⁻¹)
  (hflip : ∀ i, conjugationLabel s⁻¹ v i = flip i)

include hsTorus hconjugation hvTorus hvs hflip in
theorem inverse_parameter (i : Triple 3) : J s⁻¹ i = J s (flip i) := by
  have h := hconjugation s⁻¹ v hsTorus hvTorus hvs (flip i)
  simpa only [hflip, flip_square] using h

include hinjective hrational hlabel hs hcommon hcoprime hroot hSV hzeta
  hsTorus hconjugation hvTorus hvs hflip in
theorem conjugate_value (i : Triple 3) (g : T) :
    star (J s i g) = J s (flip i) g := by
  have hzpow : (zeta : ℂ) ^ 3 = 1 := by
    simpa only [IntermediateField.coe_pow, OneMemClass.coe_one] using
      congrArg (fun z : cyclotomicClosure => (z : ℂ)) hzeta.pow_eq_one
  have hzcube : (zeta : ℂ) ^ 2 = (zeta : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [pow_succ] using hzpow)
  have hzconj : closureConjugation zeta = zeta ^ 2 := by
    apply Subtype.ext
    rw [closureConjugation_coe, IntermediateField.coe_pow, hzcube]
    exact (Complex.inv_eq_conj
      (Complex.norm_eq_one_of_pow_eq_one hzpow (by decide))).symm
  have hp : zeta ^ exponent closureConjugation = zeta ^ 2 :=
    (cubic_root_power s hs hcommon exponent hroot zeta hzeta closureConjugation).symm.trans hzconj
  rw [pow_eq_pow_mod (exponent closureConjugation) hzeta.pow_eq_one,
    pow_eq_pow_mod 2 hzeta.pow_eq_one] at hp
  have hr : exponent closureConjugation % 3 = 2 :=
    hzeta.pow_inj (Nat.mod_lt _ (by decide)) (by decide) hp
  have hsquare : s ^ 2 = s⁻¹ := eq_inv_iff_mul_eq_one.mpr (by
    simpa only [pow_succ, hs] using pow_orderOf_eq_one s)
  have he := congrArg (fun chi : Irr T => chi g)
    (hSV closureConjugation (exponent closureConjugation)
      (hcoprime closureConjugation) (hroot closureConjugation) i)
  rw [Irr.galoisConjugate_apply, closureConjugation_coe, Irr.closureValue_coe,
    coefficient_label_fixed unipotent hinjective hrational hU coefficientLabel hlabel,
    parameter_residue s hs _ 2 hr, hsquare,
    inverse_parameter s J dualTorus hsTorus conjugationLabel hconjugation v hvTorus hvs hflip i] at he
  exact he

variable (phi gamma : MulAut T) (p : ℕ)
  (hfield : ∀ i g, J s i g = J (s ^ p) i (phi.symm g))
  (hgraph : ∀ i g, J s i g = J s (flip i) (gamma.symm g))

include hgraph in
theorem graph_value (i : Triple 3) (g : T) :
    J s i (gamma g) = J s (flip i) g := by
  simpa only [gamma.symm_apply_apply] using hgraph i (gamma g)

include hs hsTorus hconjugation hvTorus hvs hflip hfield in
theorem field_value (i : Triple 3) (g : T) :
    (p % 3 = 1 → J s i (phi g) = J s i g) ∧
    (p % 3 = 2 → J s i (phi g) = J s (flip i) g) := by
  constructor
  · intro hp
    simpa only [phi.symm_apply_apply, parameter_residue s hs p 1 hp, pow_one]
      using hfield i (phi g)
  · intro hp
    have hsquare : s ^ 2 = s⁻¹ := eq_inv_iff_mul_eq_one.mpr (by
      simpa only [pow_succ, hs] using pow_orderOf_eq_one s)
    simpa only [phi.symm_apply_apply, parameter_residue s hs p 2 hp, hsquare,
      inverse_parameter s J dualTorus hsTorus conjugationLabel hconjugation v hvTorus hvs hflip i]
      using hfield i (phi g)

variable {N S : Type*} [Group N] [Finite N] [Group S]
  (pi : T →* N) (hpi : Function.Surjective pi)
  (rho : Triple 3 → OrdinaryIrreducibleCharacter N)
  (hinflate : ∀ i t, J s i t = (rho i).character (pi t))
  (phiN gammaN : MulAut N)
  (hphiN : ∀ t, pi (phi t) = phiN (pi t))
  (hgammaN : ∀ t, pi (gamma t) = gammaN (pi t))
  (iS : S →* N) (chi : S → ℂ)

/- The SAME original rho, with its actual simple restriction, supplies the
cubic/graph/cyclic-generator inputs to the existing upper/pair callers. -/
include hinjective hrational hlabel hs hcommon hcoprime hroot hSV hzeta
  hsTorus hconjugation hvTorus hvs hflip hfield hgraph hpi hinflate hphiN hgammaN in
theorem original_rho_inputs (i : Triple 3)
    (horiented : i = (0,1,2) ∨ i = (0,2,1))
    (hrestriction : ∀ x, (rho i).character (iS x) = chi x)
    (hchi : characterField chi = cyclotomicField 3) :
    (rho i).field = cyclotomicField 3 ∧
    (∀ n, (rho i).character (gammaN n) = star ((rho i).character n)) ∧
    (p % 3 = 1 → ∀ n, (rho i).character (phiN n) = (rho i).character n) ∧
    (p % 3 = 2 →
      (∀ n, (rho i).character ((gammaN * phiN) n) = (rho i).character n) ∧
      (∀ n, (rho i).character ((phiN ^ 2) n) = (rho i).character n)) := by
  have hupper := cubic_field_bound unipotent hinjective hrational hU coefficientLabel hlabel
    s hs hcommon J hT exponent hcoprime hroot hSV zeta hzeta i
  have hfieldEq : (J s i).field = (rho i).field := by
    change characterField (J s i : T → ℂ) = characterField (rho i).character
    rw [show (J s i : T → ℂ) = (rho i).character ∘ pi from funext (hinflate i)]
    exact characterField_comp_eq_of_surjective _ _ hpi
  have hg : ∀ j n, (rho j).character (gammaN n) = (rho (flip j)).character n := by
    intro j n
    obtain ⟨t, rfl⟩ := hpi n
    rw [← hgammaN, ← hinflate, ← hinflate]
    exact graph_value s J gamma hgraph j t
  have hp := fun j t => field_value s hs J dualTorus hsTorus conjugationLabel hconjugation v hvTorus hvs hflip phi p hfield j t
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm (hfieldEq ▸ hupper)
    rw [← hchi, ← show (rho i).character ∘ iS = chi from funext hrestriction]
    exact characterField_comp_le _ _
  · intro n
    obtain ⟨t, rfl⟩ := hpi n
    rw [hg, ← hinflate, ← hinflate]
    exact (conjugate_value unipotent hinjective hrational hU coefficientLabel hlabel
      s hs hcommon J hT exponent hcoprime hroot hSV zeta hzeta
      dualTorus hsTorus conjugationLabel hconjugation v hvTorus hvs hflip i t).symm
  · intro hp1 n
    obtain ⟨t, rfl⟩ := hpi n
    rw [← hphiN, ← hinflate, ← hinflate]
    exact (hp i t).1 hp1
  · intro hp2
    have hpf : ∀ j n, (rho j).character (phiN n) = (rho (flip j)).character n := by
      intro j n
      obtain ⟨t, rfl⟩ := hpi n
      rw [← hphiN, ← hinflate, ← hinflate]
      exact (hp j t).2 hp2
    constructor
    · intro n
      rw [MulAut.mul_apply, hg, hpf, flip_square]
    · intro n
      rw [pow_two, MulAut.mul_apply, hpf, hpf, flip_square]

end Feit.E6ZeroOrientedJordanInputsR57
