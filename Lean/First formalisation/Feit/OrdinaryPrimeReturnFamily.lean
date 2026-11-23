import Feit.OrdinaryInertiaReturnHom

/-! A cyclic subgroup of the actual return image supplies a finite family of
actual return lines. Each member is lifted to a genuine prime-inertia
automorphism. The lifts need not form a subgroup: the line family itself is
a proved homomorphism, and every lift satisfies the required literal return. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryInertiaReturnHom

open NumberField
variable {G : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (θ : Irr N) (X : CharacterExtensions N θ)
  (R : FiniteCyclotomicRealisation X.val.realization)
  (P : Ideal (𝓞 R.field))
  (hθ : ∀ σ : inertia N θ X R P, FixesFieldInCyclotomicClosure θ.field σ.val)
  (hG : BrauerRealisationInput G)
  (hroots : ∀ σ : inertia N θ X R P, ∀ z : cyclotomicClosure,
    z ^ Nat.card (G ⧸ N) = 1 → σ.val z = z)

local notation "f" => hom N θ X R P hθ hG hroots

abbrev returnSubgroup (σ : inertia N θ X R P) := Subgroup.zpowers (f σ)

theorem returnSubgroup_le_range (σ : inertia N θ X R P) :
    returnSubgroup N θ X R P hθ hG hroots σ ≤ (f).range :=
  Subgroup.zpowers_le.mpr ⟨σ, rfl⟩

def familyLift (σ : inertia N θ X R P)
    (q : returnSubgroup N θ X R P hθ hG hroots σ) : inertia N θ X R P :=
  Classical.choose (returnSubgroup_le_range N θ X R P hθ hG hroots σ q.property)

theorem familyLift_spec (σ : inertia N θ X R P)
    (q : returnSubgroup N θ X R P hθ hG hroots σ) :
    f (familyLift N θ X R P hθ hG hroots σ q) = q.val :=
  Classical.choose_spec (returnSubgroup_le_range N θ X R P hθ hG hroots σ q.property)

def lineFamily (σ : inertia N θ X R P) :
    returnSubgroup N θ X R P hθ hG hroots σ →* (G →* ℂˣ) :=
  (MonoidHom.compHom' (QuotientGroup.mk' N)).comp
    (returnSubgroup N θ X R P hθ hG hroots σ).subtype

theorem lineFamily_kills (σ : inertia N θ X R P)
    (q : returnSubgroup N θ X R P hθ hG hroots σ) (n : N) :
    lineFamily N θ X R P hθ hG hroots σ q n = 1 := by
  change q.val (QuotientGroup.mk' N (n : G)) = 1
  have hn : QuotientGroup.mk' N (n : G) = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
  rw [hn, map_one]

theorem family_return (σ : inertia N θ X R P)
    (q : returnSubgroup N θ X R P hθ hG hroots σ) :
    Irr.galoisConjugate hG (familyLift N θ X R P hθ hG hroots σ q).val X.val =
      X.val.twist (lineFamily N θ X R P hθ hG hroots σ q) := by
  rw [return_eq N θ X R P hθ hG hroots]
  rw [familyLift_spec]
  rfl

theorem family_inertia (σ : inertia N θ X R P)
    (q : returnSubgroup N θ X R P hθ hG hroots σ) :
    R.coefficientRestriction (familyLift N θ X R P hθ hG hroots σ q).val ∈
      P.inertia (R.field ≃ₐ[ℚ] R.field) :=
  inertia_mem N θ X R P (familyLift N θ X R P hθ hG hroots σ q)

theorem returnSubgroup_card (σ : inertia N θ X R P) {p : ℕ}
    (hp : orderOf (f σ) = p) :
    Nat.card (returnSubgroup N θ X R P hθ hG hroots σ) = p :=
  (Nat.card_zpowers _).trans hp

private theorem orderOf_comp_of_surjective {A B C : Type*}
    [Group A] [Group B] [CommGroup C]
    (π : A →* B) (hπ : Function.Surjective π) (ν : B →* C) :
    orderOf (ν.comp π) = orderOf ν := by
  apply orderOf_injective (MonoidHom.compHom' π)
  intro μ ν h
  apply MonoidHom.ext
  intro b
  obtain ⟨a, rfl⟩ := hπ b
  exact DFunLike.congr_fun h a

theorem family_order_on_complement {H : Type} [Group H]
    (ι : H →* G) (hι : Function.Surjective ((QuotientGroup.mk' N).comp ι))
    (σ : inertia N θ X R P) {p : ℕ} (hp : orderOf (f σ) = p) :
    ∃ q : returnSubgroup N θ X R P hθ hG hroots σ,
      orderOf ((lineFamily N θ X R P hθ hG hroots σ q).comp ι) = p := by
  refine ⟨⟨f σ, Subgroup.mem_zpowers _⟩, ?_⟩
  exact (orderOf_comp_of_surjective ((QuotientGroup.mk' N).comp ι) hι (f σ)).trans hp

variable [IsCyclic (G ⧸ N)]
local instance : Finite (G ⧸ N →* ℂˣ) := ExtensionReturnHom.lineGroup_finite

/-- A nontrivial actual return image in a p-power cyclic quotient contains
an actual return of exact order p. -/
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
      (ExtensionReturnHom.lineGroup_card.trans hcard).dvd))
  subst r
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hrdvd
  obtain ⟨σ, hσ⟩ := x.property
  exact ⟨σ, hσ ▸ (Subgroup.orderOf_coe x).trans hx⟩

/-- The source two-prime quotient supplies an actual return line of order
two or three. The return image and its prime elements are constructed. -/
theorem exists_two_or_three_order_return {a b : ℕ}
    (hcard : Nat.card (G ⧸ N) = 2 ^ a * 3 ^ b) (hne : f ≠ 1) :
    ∃ p : ℕ, (p = 2 ∨ p = 3) ∧ ∃ σ : inertia N θ X R P, orderOf (f σ) = p :=
  TwoPrimeGroupImage.exists_prime_order_map f
    (ExtensionReturnHom.lineGroup_card.trans hcard) hne

end Feit.OrdinaryInertiaReturnHom
