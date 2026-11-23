import Feit.CyclicNormCarrierGalois
import Feit.CyclotomicLinearCharacter
import Feit.CyclotomicMatchedConstructor

/-! Raw cyclic carriers for the two-prime E7 toral construction.
Only subgroup, line, scalar and original lift equations are inputs. The
carrier intersection, supplement, lower character and its exact matrix
realization are constructed. There is no dyadic restriction on L. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7ToralRawCarrierR54

variable {A : Type} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (phi : A) (L m : ℕ) (K : IntermediateField ℚ ℂ) (z : cyclotomicClosureˣ)

structure RawCarrier (j : Fin L) where
  subgroup : Subgroup A
  proper : subgroup < N
  beta : subgroup →* ℂˣ
  field : characterField (fun x => (beta x : ℂ)) = K
  central : subgroup
  lift : A
  lift_quotient : QuotientGroup.mk' N lift = QuotientGroup.mk' N phi
  lift_centralizes : lift ∈ Subgroup.centralizer (subgroup : Set A)
  power : lift ^ (L * m) = (central : A) ^ (m * j.val)
  beta_central : (beta central : ℂ) = (z : ℂ) ^ L
  centralizer_le : Subgroup.centralizer (N : Set A) ≤ subgroup

namespace RawCarrier
variable {N phi L m K z} {j : Fin L} (D : RawCarrier N phi L m K z j)
    (hgen : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (QuotientGroup.mk' N phi))
    (hcard : Nat.card (A ⧸ N) = L * m)

include hgen hcard in
theorem period : CyclicNormCarrier.period N D.lift = L * m := by
  change orderOf (QuotientGroup.mk' N D.lift) = L * m
  rw [D.lift_quotient, orderOf_eq_card_of_forall_mem_zpowers hgen, hcard]

include hgen hcard in
theorem power_mem : D.lift ^ CyclicNormCarrier.period N D.lift ∈ D.subgroup := by
  rw [D.period hgen hcard, D.power]
  exact D.subgroup.pow_mem D.central.property _

include hgen hcard in
theorem value_power :
    Units.map cyclotomicClosure.subtype.toMonoidHom (z ^ j.val) ^
      CyclicNormCarrier.period N D.lift =
    D.beta ⟨D.lift ^ CyclicNormCarrier.period N D.lift, D.power_mem hgen hcard⟩ := by
  apply Units.ext
  have hsub : (⟨D.lift ^ CyclicNormCarrier.period N D.lift,
      D.power_mem hgen hcard⟩ : D.subgroup) = D.central ^ (m * j.val) := by
    apply Subtype.ext
    change D.lift ^ CyclicNormCarrier.period N D.lift = (D.central : A) ^ (m * j.val)
    rw [D.period hgen hcard]
    exact D.power
  rw [hsub]
  simp only [map_pow]
  change ((z : ℂ) ^ j.val) ^ CyclicNormCarrier.period N D.lift =
    (D.beta D.central : ℂ) ^ (m * j.val)
  rw [D.period hgen hcard, D.beta_central]
  simp only [← pow_mul]
  congr 1
  ring

def line : CyclicNormCarrier.carrier D.subgroup D.lift →* ℂˣ :=
  CyclicNormCarrier.line N D.subgroup D.lift D.proper.le D.lift_centralizes
    (D.power_mem hgen hcard) D.beta
    (Units.map cyclotomicClosure.subtype.toMonoidHom (z ^ j.val))
    (D.value_power hgen hcard)

theorem line_subgroup (x : D.subgroup) :
    D.line hgen hcard (Subgroup.inclusion
      (CyclicNormCarrier.le_carrier D.subgroup D.lift) x) = D.beta x :=
  CyclicNormCarrier.line_subgroup N D.subgroup D.lift D.proper.le D.lift_centralizes
    (D.power_mem hgen hcard) D.beta _ (D.value_power hgen hcard) x

include hgen hcard in
theorem intersection :
    N ⊓ CyclicNormCarrier.carrier D.subgroup D.lift = D.subgroup := by
  rw [inf_comm]
  exact CyclicNormCarrier.intersection N D.subgroup D.lift D.proper.le
    D.lift_centralizes (D.power_mem hgen hcard)

include hgen in
theorem cover : N ⊔ CyclicNormCarrier.carrier D.subgroup D.lift = ⊤ := by
  apply CyclicNormCarrier.ambient_cover
  rw [D.lift_quotient]
  exact top_unique (fun q _ => hgen q)

include hgen hcard in
theorem geometry : MatchedPairGeometry N
    (CyclicNormCarrier.carrier D.subgroup D.lift) where
  normal := inferInstance
  centralizer_le := D.centralizer_le.trans (CyclicNormCarrier.le_carrier D.subgroup D.lift)
  factor := by
    intro x
    have hx : x ∈ N ⊔ CyclicNormCarrier.carrier D.subgroup D.lift := by
      rw [D.cover hgen]
      trivial
    obtain ⟨n, hn, h, hh, he⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    exact ⟨⟨n, hn⟩, ⟨h, hh⟩, he.symm⟩
  lower_proper := by rw [D.intersection hgen hcard]; exact D.proper

def normalEquiv :
    (N ⊓ CyclicNormCarrier.carrier D.subgroup D.lift : Subgroup A) ≃* D.subgroup :=
  MulEquiv.subgroupCongr (D.intersection hgen hcard)

def lowerLine :
    (N ⊓ CyclicNormCarrier.carrier D.subgroup D.lift : Subgroup A) →* ℂˣ :=
  D.beta.comp (D.normalEquiv hgen hcard).toMonoidHom

def alpha : OrdinaryIrreducibleCharacter
    (N ⊓ CyclicNormCarrier.carrier D.subgroup D.lift : Subgroup A) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter (D.lowerLine hgen hcard)

theorem alpha_field : (D.alpha hgen hcard).field = K := by
  change characterField (D.alpha hgen hcard).character = _
  have he : (D.alpha hgen hcard).character =
      (fun x => (D.beta x : ℂ)) ∘ (D.normalEquiv hgen hcard) := by
    funext x
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ x
  rw [he, characterField_comp_eq_of_surjective _ _ (D.normalEquiv hgen hcard).surjective]
  exact D.field

theorem line_normal
    (x : (N ⊓ CyclicNormCarrier.carrier D.subgroup D.lift : Subgroup A)) :
    D.line hgen hcard ⟨(x : A), x.property.2⟩ = D.lowerLine hgen hcard x :=
  D.line_subgroup hgen hcard (D.normalEquiv hgen hcard x)

theorem lower_affords
    (x : (N ⊓ CyclicNormCarrier.carrier D.subgroup D.lift : Subgroup A)) :
    ((CyclotomicLinearCharacter.representation (D.line hgen hcard)).character
      ⟨(x : A), x.property.2⟩ : ℂ) = (D.alpha hgen hcard).character x := by
  rw [CyclotomicLinearCharacter.character_coe, D.line_normal hgen hcard]
  exact (OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ x).symm

def scalarCharacter : Subgroup.centralizer (N : Set A) →* cyclotomicClosureˣ :=
  (LinearCharacterGalois.closure D.beta).comp (Subgroup.inclusion D.centralizer_le)

theorem lower_scalar (d : Subgroup.centralizer (N : Set A))
    (v : Fin 1 → cyclotomicClosure) :
    CyclotomicLinearCharacter.representation (D.line hgen hcard)
      ⟨(d : A), (D.geometry hgen hcard).centralizer_le d.property⟩ v =
        (D.scalarCharacter d : cyclotomicClosure) • v := by
  rw [CyclotomicLinearCharacter.representation_apply]
  congr 1
  apply Subtype.ext
  rw [LinearCharacterGalois.closure_coe]
  change _ = ((LinearCharacterGalois.closure D.beta
    ⟨(d : A), D.centralizer_le d.property⟩ : cyclotomicClosure) : ℂ)
  rw [LinearCharacterGalois.closure_coe]
  exact congrArg (fun x : ℂˣ => (x : ℂ))
    (D.line_subgroup hgen hcard ⟨(d : A), D.centralizer_le d.property⟩)

end RawCarrier
end Feit.E7ToralRawCarrierR54
