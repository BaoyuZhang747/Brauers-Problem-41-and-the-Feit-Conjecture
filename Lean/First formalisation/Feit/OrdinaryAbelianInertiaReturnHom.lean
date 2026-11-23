import Feit.OrdinaryInertiaReturnArithmetic
import Feit.OrdinaryPrimeReturnFamily

/-! Actual prime inertia returns for an abelian quotient. The cocycle becomes
a homomorphism because inertia fixes quotient lines; the latter is derived
arithmetically from coprimality with the quotient exponent. No cyclicity or
fixedness of all quotient-cardinality roots is required. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryAbelianInertiaReturnHom

open NumberField
open scoped IsMulCommutative
open OrdinaryInertiaReturnHom (inertia inertia_mem toFieldFixer)

theorem lineGroup_finite {A : Type*} [Group A] [Finite A]
    [IsMulCommutative A] : Finite (A →* ℂˣ) := by
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ).some
  exact Finite.of_injective e e.injective

theorem lineGroup_card {A : Type*} [Group A] [Finite A]
    [IsMulCommutative A] : Nat.card (A →* ℂˣ) = Nat.card A := by
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ

variable {G : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (θ : Irr N) (X : CharacterExtensions N θ)
  (R : FiniteCyclotomicRealisation X.val.realization)
  (P : Ideal (𝓞 R.field))

omit [N.Normal] in
private theorem field_le_closure : θ.field ≤ cyclotomicClosure := by
  simpa only [Irr.realization_field] using θ.realization.hasCyclotomicConductor.le_closure

variable (hθ : ∀ σ : inertia N θ X R P, FixesFieldInCyclotomicClosure θ.field σ.val)
  (hG : BrauerRealisationInput G)
  (hlines : ∀ σ : inertia N θ X R P, ∀ ν : G ⧸ N →* ℂˣ,
    LinearCharacterGalois.coefficient σ.val ν = ν)

def hom : inertia N θ X R P →* (G ⧸ N →* ℂˣ) where
  toFun σ := CyclicNormExtensionReturns.returnLine N θ X θ.field
    (field_le_closure N θ) le_rfl hG (toFieldFixer N θ X R P hθ σ)
  map_one' := by
    rw [map_one]
    exact CyclicNormExtensionReturns.returnLine_eq_one_of_fixed N θ X θ.field
      (field_le_closure N θ) le_rfl hG 1 (fun _ _ => rfl)
  map_mul' σ τ := by
    rw [map_mul, CyclicNormExtensionReturns.returnLine_mul]
    apply congrArg (fun z => CyclicNormExtensionReturns.returnLine N θ X θ.field
      (field_le_closure N θ) le_rfl hG (toFieldFixer N θ X R P hθ σ) * z)
    exact hlines σ _

theorem return_eq (σ : inertia N θ X R P) :
    Irr.galoisConjugate hG σ.val X.val =
      X.val.twist ((hom N θ X R P hθ hG hlines σ).comp (QuotientGroup.mk' N)) := by
  exact (congrArg Subtype.val
    (CyclicNormExtensionReturns.returnLine_smul N θ X θ.field
      (field_le_closure N θ) le_rfl hG (toFieldFixer N θ X R P hθ σ))).symm

theorem hom_eq_one_iff (σ : inertia N θ X R P) :
    hom N θ X R P hθ hG hlines σ = 1 ↔ Irr.galoisConjugate hG σ.val X.val = X.val := by
  change CyclicNormExtensionReturns.returnLine N θ X θ.field
    (field_le_closure N θ) le_rfl hG (toFieldFixer N θ X R P hθ σ) = 1 ↔ _
  rw [FiniteCyclicReturnKernel.returnLine_eq_one_iff]
  exact (Irr.galoisConjugate_eq_self_iff hG σ.val X.val).symm

theorem hom_trivial_iff : hom N θ X R P hθ hG hlines = 1 ↔
    ∀ σ : inertia N θ X R P, Irr.galoisConjugate hG σ.val X.val = X.val := by
  constructor
  · intro he σ
    apply (hom_eq_one_iff N θ X R P hθ hG hlines σ).mp
    exact DFunLike.congr_fun he σ
  · intro he
    exact MonoidHom.ext (fun σ => (hom_eq_one_iff N θ X R P hθ hG hlines σ).mpr (he σ))

local notation "f" => hom N θ X R P hθ hG hlines

abbrev returnSubgroup (σ : inertia N θ X R P) := Subgroup.zpowers (f σ)

theorem returnSubgroup_le_range (σ : inertia N θ X R P) :
    returnSubgroup N θ X R P hθ hG hlines σ ≤ (f).range :=
  Subgroup.zpowers_le.mpr ⟨σ, rfl⟩

def familyLift (σ : inertia N θ X R P)
    (q : returnSubgroup N θ X R P hθ hG hlines σ) : inertia N θ X R P :=
  Classical.choose (returnSubgroup_le_range N θ X R P hθ hG hlines σ q.property)

theorem familyLift_spec (σ : inertia N θ X R P)
    (q : returnSubgroup N θ X R P hθ hG hlines σ) :
    f (familyLift N θ X R P hθ hG hlines σ q) = q.val :=
  Classical.choose_spec (returnSubgroup_le_range N θ X R P hθ hG hlines σ q.property)

def lineFamily (σ : inertia N θ X R P) :
    returnSubgroup N θ X R P hθ hG hlines σ →* (G →* ℂˣ) :=
  (MonoidHom.compHom' (QuotientGroup.mk' N)).comp
    (returnSubgroup N θ X R P hθ hG hlines σ).subtype

theorem lineFamily_kills (σ : inertia N θ X R P)
    (q : returnSubgroup N θ X R P hθ hG hlines σ) (n : N) :
    lineFamily N θ X R P hθ hG hlines σ q n = 1 := by
  change q.val (QuotientGroup.mk' N (n : G)) = 1
  have hn : QuotientGroup.mk' N (n : G) = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
  rw [hn, map_one]

theorem family_return (σ : inertia N θ X R P)
    (q : returnSubgroup N θ X R P hθ hG hlines σ) :
    Irr.galoisConjugate hG (familyLift N θ X R P hθ hG hlines σ q).val X.val =
      X.val.twist (lineFamily N θ X R P hθ hG hlines σ q) := by
  rw [return_eq N θ X R P hθ hG hlines, familyLift_spec]
  rfl

theorem family_inertia (σ : inertia N θ X R P)
    (q : returnSubgroup N θ X R P hθ hG hlines σ) :
    R.coefficientRestriction (familyLift N θ X R P hθ hG hlines σ q).val ∈
      P.inertia (R.field ≃ₐ[ℚ] R.field) :=
  inertia_mem N θ X R P (familyLift N θ X R P hθ hG hlines σ q)

theorem returnSubgroup_card (σ : inertia N θ X R P) {p : ℕ}
    (hp : orderOf (f σ) = p) :
    Nat.card (returnSubgroup N θ X R P hθ hG hlines σ) = p :=
  (Nat.card_zpowers _).trans hp

theorem family_order (σ : inertia N θ X R P) {p : ℕ}
    (hp : orderOf (f σ) = p) :
    ∃ q : returnSubgroup N θ X R P hθ hG hlines σ,
      orderOf (lineFamily N θ X R P hθ hG hlines σ q) = p := by
  refine ⟨⟨f σ, Subgroup.mem_zpowers _⟩, ?_⟩
  change orderOf ((f σ).comp (QuotientGroup.mk' N)) = p
  have hinj : Function.Injective (MonoidHom.compHom' (P := ℂˣ) (QuotientGroup.mk' N)) := by
    intro μ ν h
    apply MonoidHom.ext
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact DFunLike.congr_fun h g
  exact (orderOf_injective (MonoidHom.compHom' (QuotientGroup.mk' N)) hinj (f σ)).trans hp

variable [IsMulCommutative (G ⧸ N)]
local instance : Finite (G ⧸ N →* ℂˣ) := lineGroup_finite

theorem exists_order_p_return {p a : ℕ} [Fact p.Prime]
    (hcard : Nat.card (G ⧸ N) = p ^ a) (hne : f ≠ 1) :
    ∃ σ : inertia N θ X R P, orderOf (f σ) = p := by
  have hrange : (f).range ≠ ⊥ := by
    intro he
    apply hne
    apply MonoidHom.ext
    intro σ
    have hm : f σ ∈ (⊥ : Subgroup (G ⧸ N →* ℂˣ)) :=
      he ▸ (show f σ ∈ (f).range from ⟨σ, rfl⟩)
    exact hm
  have hn : Nat.card (f).range ≠ 1 := fun h => hrange ((f).range.eq_bot_of_card_eq h)
  obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hn
  have hrp : r = p := Nat.prime_eq_prime_of_dvd_pow hr (Fact.out : p.Prime)
    (hrdvd.trans ((f).range.card_subgroup_dvd_card.trans
      (lineGroup_card.trans hcard).dvd))
  subst r
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hrdvd
  obtain ⟨σ, hσ⟩ := x.property
  exact ⟨σ, hσ ▸ (Subgroup.orderOf_coe x).trans hx⟩

end Feit.OrdinaryAbelianInertiaReturnHom
