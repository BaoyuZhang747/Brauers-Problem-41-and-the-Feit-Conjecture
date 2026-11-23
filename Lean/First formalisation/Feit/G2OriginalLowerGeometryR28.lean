import Feit.G2OriginalFaithfulAmbientR28
import Feit.G2OriginalOddExistentialReturnR28
import Feit.G2OriginalTrivialLowerR28
import Feit.CentralInflationSourceR11

/-! Actual geometry and lower normal trace for the two original G2 lower
carriers. The centralizer is derived from the SAME automorphism dictionary;
properness and the exact lower field are composed from accepted conclusions. -/
noncomputable section
namespace Feit.G2OriginalLowerGeometryR28
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open CyclicAutomorphismAmbient CyclicNormCarrier

theorem carrier_cover {S : Type*} [Group S] [Finite S] (phi : MulAut S)
    (M : Subgroup (Ambient phi)) (h : Ambient phi)
    (hh : h.right = generatorAut phi) : normal phi ⊔ carrier M h = ⊤ := by
  apply ambient_cover (normal phi) M h
  have hq : QuotientGroup.mk' (normal phi) h = CyclicAutomorphismAmbient.generator phi := by
    apply (quotientEquiv phi).injective
    exact hh
  rw [hq]
  apply top_unique
  intro x _
  exact generator_spans phi x

variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : fixed sigma 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma (2 * f))]
  (A : AutomorphismRecognition sigma f (Nat.mul_pos (by decide) hf))

local notation "phi" => automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)

section Odd
open G2OriginalOddLangR28
variable (a : X)
  (ha : a⁻¹ * sigma^[2 * f] a = (G2OriginalFixedSixR28.originalV sigma recognition : X)⁻¹)
  (hodd : Odd f)

local notation "M" => langLower sigma recognition f hf a ha
local notation "h" => langElement sigma recognition f hf a ha
local notation "H" => carrier M h

include A hodd in
theorem odd_intersection : normal phi ⊓ H = M :=
  (inf_comm (normal phi) H).trans (same_carrier_line sigma recognition f hf a ha hodd A.order).1

include A hodd in
theorem odd_geometry
    (hcard : Nat.card (fixed sigma (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1)) :
    MatchedPairGeometry (normal phi) H where
  normal := inferInstance
  centralizer_le := by
    rw [G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f _ A]
    exact bot_le
  factor := CentralInflationSourceR11.factor_of_sup_top (normal phi) H
    (carrier_cover phi M h rfl)
  lower_proper := by
    rw [odd_intersection sigma recognition f hf A a ha hodd]
    exact G2OriginalLangPropernessR28.lower_lt_normal sigma recognition f hf a ha hcard

def oddIntersectionEquiv : (normal phi ⊓ H : Subgroup (Ambient phi)) ≃* M :=
  MulEquiv.subgroupCongr (odd_intersection sigma recognition f hf A a ha hodd)

def oddAlpha : OrdinaryIrreducibleCharacter (normal phi ⊓ H : Subgroup (Ambient phi)) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter
    ((beta sigma recognition f hf a ha).comp
      (oddIntersectionEquiv sigma recognition f hf A a ha hodd).toMonoidHom)

theorem oddAlpha_field : (oddAlpha sigma recognition f hf A a ha hodd).field = cyclotomicField 3 := by
  change characterField (oddAlpha sigma recognition f hf A a ha hodd).character = _
  have he : (oddAlpha sigma recognition f hf A a ha hodd).character =
      (fun m => (beta sigma recognition f hf a ha m : ℂ)) ∘
        oddIntersectionEquiv sigma recognition f hf A a ha hodd := by
    funext m
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ m
  rw [he, characterField_comp_eq_of_surjective _ _
    (oddIntersectionEquiv sigma recognition f hf A a ha hodd).surjective]
  exact beta_field sigma recognition f hf a ha

theorem odd_lower_trace (Y : H →* ℂˣ)
    (hY : ∀ l : G2OriginalFixedSixR28.lower sigma recognition,
      Y (Subgroup.inclusion (le_carrier M h) (langEquiv sigma recognition f hf a ha l)) =
        G2OriginalFixedSixR28.originalLambda sigma recognition l)
    (m : (normal phi ⊓ H : Subgroup (Ambient phi))) :
    (Y ⟨(m : Ambient phi), m.property.2⟩ : ℂ) =
      (oddAlpha sigma recognition f hf A a ha hodd).character m := by
  let l := (langEquiv sigma recognition f hf a ha).symm
    (oddIntersectionEquiv sigma recognition f hf A a ha hodd m)
  have hl : langEquiv sigma recognition f hf a ha l =
      oddIntersectionEquiv sigma recognition f hf A a ha hodd m :=
    (langEquiv sigma recognition f hf a ha).apply_symm_apply _
  have he : Subgroup.inclusion (le_carrier M h) (langEquiv sigma recognition f hf a ha l) =
      (⟨(m : Ambient phi), m.property.2⟩ : H) := by
    apply Subtype.ext
    exact congrArg (fun x : M => (x : Ambient phi)) hl
  have hv := congrArg (fun z : ℂˣ => (z : ℂ)) (hY l)
  rw [he] at hv
  have hb := beta_original sigma recognition f hf a ha l
  rw [hl] at hb
  rw [oddAlpha, OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
  exact hv.trans (congrArg (fun z : ℂˣ => (z : ℂ)) hb).symm
end Odd

section Trivial
open G2OriginalTrivialLowerR28
local notation "M" => lower sigma recognition f hf
local notation "h" => element sigma recognition f hf
local notation "H" => carrier M h

include A in
theorem trivial_intersection : normal phi ⊓ H = M :=
  (inf_comm (normal phi) H).trans (same_carrier_line sigma recognition f hf A.order).1

include A in
theorem trivial_geometry
    (hcard : Nat.card (fixed sigma (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1)) :
    MatchedPairGeometry (normal phi) H where
  normal := inferInstance
  centralizer_le := by
    rw [G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f _ A]
    exact bot_le
  factor := CentralInflationSourceR11.factor_of_sup_top (normal phi) H
    (carrier_cover phi M h rfl)
  lower_proper := by
    rw [trivial_intersection sigma recognition f hf A]
    exact lower_lt_normal sigma recognition f hf hcard

def trivialIntersectionEquiv : (normal phi ⊓ H : Subgroup (Ambient phi)) ≃* M :=
  MulEquiv.subgroupCongr (trivial_intersection sigma recognition f hf A)

def trivialAlpha : OrdinaryIrreducibleCharacter (normal phi ⊓ H : Subgroup (Ambient phi)) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter
    ((beta sigma recognition f hf).comp
      (trivialIntersectionEquiv sigma recognition f hf A).toMonoidHom)

theorem trivialAlpha_field : (trivialAlpha sigma recognition f hf A).field = cyclotomicField 3 := by
  change characterField (trivialAlpha sigma recognition f hf A).character = _
  have he : (trivialAlpha sigma recognition f hf A).character =
      (fun m => (beta sigma recognition f hf m : ℂ)) ∘
        trivialIntersectionEquiv sigma recognition f hf A := by
    funext m
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ m
  rw [he, characterField_comp_eq_of_surjective _ _
    (trivialIntersectionEquiv sigma recognition f hf A).surjective]
  exact beta_field sigma recognition f hf

theorem trivial_lower_trace (Y : H →* ℂˣ)
    (hY : ∀ l : G2OriginalFixedThreeR28.lower sigma recognition,
      Y (Subgroup.inclusion (le_carrier M h) (lowerEquiv sigma recognition f hf l)) =
        G2OriginalFixedThreeR28.originalPsi sigma recognition l)
    (m : (normal phi ⊓ H : Subgroup (Ambient phi))) :
    (Y ⟨(m : Ambient phi), m.property.2⟩ : ℂ) =
      (trivialAlpha sigma recognition f hf A).character m := by
  let l := (lowerEquiv sigma recognition f hf).symm
    (trivialIntersectionEquiv sigma recognition f hf A m)
  have hl : lowerEquiv sigma recognition f hf l =
      trivialIntersectionEquiv sigma recognition f hf A m :=
    (lowerEquiv sigma recognition f hf).apply_symm_apply _
  have he : Subgroup.inclusion (le_carrier M h) (lowerEquiv sigma recognition f hf l) =
      (⟨(m : Ambient phi), m.property.2⟩ : H) := by
    apply Subtype.ext
    exact congrArg (fun x : M => (x : Ambient phi)) hl
  have hv := congrArg (fun z : ℂˣ => (z : ℂ)) (hY l)
  rw [he] at hv
  have hb := beta_original sigma recognition f hf l
  rw [hl] at hb
  rw [trivialAlpha, OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
  exact hv.trans (congrArg (fun z : ℂˣ => (z : ℂ)) hb).symm
end Trivial

end Feit.G2OriginalLowerGeometryR28
