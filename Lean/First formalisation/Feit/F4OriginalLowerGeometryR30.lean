import Feit.F4FixedCyclicLowerR29
import Feit.G2OriginalFaithfulAmbientR28
import Feit.CentralInflationSourceR11

/-! Geometry and lower normal trace for the SAME original fixed C8.
The generic automorphism dictionary is reused with its F4 interpretation.
Properness follows from faithful inner action and nontriviality of C8;
no extra group-order input or desired matching geometry is assumed. -/
noncomputable section
namespace Feit.F4OriginalLowerGeometryR30
open EndomorphismFixedPeriodR11 CyclicNormCarrier
open scoped IsMulCommutative

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
  (L0 : Subgroup X) [Finite L0] [IsCyclic L0]
  (hL0 : ∀ l : L0, sigma l.val = l.val) (hcard : Nat.card L0 = 8)

local notation "phi" => automorphism sigma (2 * f) hr
local notation "N" => CyclicAutomorphismAmbient.normal phi
local notation "M" => F4FixedCyclicLowerR29.lower sigma (2 * f) hr L0 hL0
local notation "h" => F4FixedCyclicLowerR29.element sigma (2 * f) hr L0 hL0
local notation "H" => carrier M h

include A hcard in
theorem lower_lt_normal : M < N := by
  refine lt_iff_le_and_ne.mpr ⟨LangCarrierGeometryR11.lower_le_normal
    sigma (2 * f) hr L0 hL0 1 1 (F4FixedCyclicLowerR29.trivialLang sigma (2 * f)), ?_⟩
  intro he
  let e := F4FixedCyclicLowerR29.lowerEquiv sigma (2 * f) hr L0 hL0
  have hall (l : L0) : l = 1 := by
    have hc : (e l : CyclicAutomorphismAmbient.Ambient phi) ∈
        Subgroup.centralizer (N : Set (CyclicAutomorphismAmbient.Ambient phi)) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro x hx
      have hxM : x ∈ M := by rw [he]; exact hx
      let m := e.symm ⟨x, hxM⟩
      have hm : (e m : CyclicAutomorphismAmbient.Ambient phi) = x :=
        congrArg Subtype.val (e.apply_symm_apply ⟨x, hxM⟩)
      rw [← hm]
      have hh := congrArg (fun t : L0 => (e t : CyclicAutomorphismAmbient.Ambient phi))
        (isMulCommutative_iff.mp inferInstance m l)
      simpa only [map_mul, Subgroup.coe_mul] using hh
    rw [G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f hr A] at hc
    have hv : (e l : CyclicAutomorphismAmbient.Ambient phi) = 1 :=
      Subgroup.mem_bot.mp hc
    apply e.injective
    apply Subtype.ext
    simpa only [map_one, Subgroup.coe_one] using hv
  have hone : Nat.card L0 = 1 := Nat.card_eq_one_iff_exists.mpr ⟨1, hall⟩
  rw [hcard] at hone
  norm_num at hone

include A in
theorem intersection : N ⊓ H = M :=
  (inf_comm N H).trans
    (F4FixedCyclicLowerR29.same_carrier_line sigma (2 * f) hr L0 hL0 A.order
      (1 : L0 →* ℂˣ)).1

theorem cover : N ⊔ H = ⊤ := by
  apply CyclicNormCarrier.ambient_cover
  have hq : QuotientGroup.mk' N h = CyclicAutomorphismAmbient.generator phi := by
    rw [F4FixedCyclicLowerR29.element_eq_outer]
    rfl
  rw [hq]
  apply top_unique
  intro x _
  exact CyclicAutomorphismAmbient.generator_spans phi x

include A hcard in
def geometry : MatchedPairGeometry N H where
  normal := inferInstance
  centralizer_le := by
    rw [G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f hr A]
    exact bot_le
  factor := CentralInflationSourceR11.factor_of_sup_top N H (cover sigma f hr L0 hL0)
  lower_proper := by
    rw [intersection sigma f hr A L0 hL0]
    exact lower_lt_normal sigma f hr A L0 hL0 hcard

def intersectionEquiv : (N ⊓ H : Subgroup (CyclicAutomorphismAmbient.Ambient phi)) ≃* M :=
  MulEquiv.subgroupCongr (intersection sigma f hr A L0 hL0)

def alpha (beta0 : L0 →* ℂˣ) :
    OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup (CyclicAutomorphismAmbient.Ambient phi)) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter
    ((F4FixedCyclicLowerR29.beta sigma (2 * f) hr L0 hL0 beta0).comp
      (intersectionEquiv sigma f hr A L0 hL0).toMonoidHom)

include hcard in
theorem alpha_field (beta0 : L0 →* ℂˣ) (hb : Function.Injective beta0) :
    (alpha sigma f hr A L0 hL0 beta0).field = cyclotomicField 8 := by
  change characterField (alpha sigma f hr A L0 hL0 beta0).character = _
  have he : (alpha sigma f hr A L0 hL0 beta0).character =
      (fun m => (F4FixedCyclicLowerR29.beta sigma (2 * f) hr L0 hL0 beta0 m : ℂ)) ∘
        intersectionEquiv sigma f hr A L0 hL0 := by
    funext m
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ m
  rw [he, characterField_comp_eq_of_surjective _ _
    (intersectionEquiv sigma f hr A L0 hL0).surjective]
  exact F4FixedCyclicLowerR29.beta_field sigma (2 * f) hr L0 hL0 hcard beta0 hb

theorem lower_trace (beta0 : L0 →* ℂˣ) (Y : H →* ℂˣ)
    (hY : ∀ l : L0, Y (Subgroup.inclusion (le_carrier M h)
      (F4FixedCyclicLowerR29.lowerEquiv sigma (2 * f) hr L0 hL0 l)) = beta0 l)
    (m : (N ⊓ H : Subgroup (CyclicAutomorphismAmbient.Ambient phi))) :
    (Y ⟨(m : CyclicAutomorphismAmbient.Ambient phi), m.property.2⟩ : ℂ) =
      (alpha sigma f hr A L0 hL0 beta0).character m := by
  let e := F4FixedCyclicLowerR29.lowerEquiv sigma (2 * f) hr L0 hL0
  let l := e.symm (intersectionEquiv sigma f hr A L0 hL0 m)
  have hl : e l = intersectionEquiv sigma f hr A L0 hL0 m := e.apply_symm_apply _
  have he : Subgroup.inclusion (le_carrier M h) (e l) =
      (⟨(m : CyclicAutomorphismAmbient.Ambient phi), m.property.2⟩ : H) := by
    apply Subtype.ext
    exact congrArg (fun x : M => (x : CyclicAutomorphismAmbient.Ambient phi)) hl
  have hv := congrArg (fun z : ℂˣ => (z : ℂ)) (hY l)
  rw [he] at hv
  rw [alpha, OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
  exact hv

end Feit.F4OriginalLowerGeometryR30
