import Feit.OrdinaryInertiaCoefficientFixed
import Feit.OrdinaryInertiaReturnHom

/-! The coefficient-return homomorphism on actual finite-prime inertia now
has arithmetic inputs only: the lower value field is unramified and the
cyclic quotient order is prime to the residue characteristic. Its lower-field
and root fixedness hypotheses are derived for the prescribed same extension X. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryInertiaReturnArithmetic
open NumberField

variable {G : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (θ : Irr N) (X : CharacterExtensions N θ)
  (R : FiniteCyclotomicRealisation X.val.realization)

omit [Finite G] [N.Normal] in
/-- The prescribed restricted character's values lie in the original
extension's fixed coefficient field. -/
theorem lower_field_le : θ.field ≤ R.field := by
  apply characterField_le_iff.mpr
  intro n
  have h : (R.representation.character (n : G) : ℂ) = θ n :=
    (R.affords n).trans ((congrFun X.val.realization_character n).trans (X.property n))
  rw [← h]
  exact (R.representation.character (n : G)).property

variable (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 R.field)) [P.IsMaximal]
  [P.LiesOver (Ideal.span {(p : ℤ)})]

/-- Actual unramifiedness supplies the exact lower-field fixedness used by
the existing coefficient-return construction. -/
theorem lower_fixed
    (he : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 θ.field) = 1)
    (σ : OrdinaryInertiaReturnHom.inertia N θ X R P) :
    FixesFieldInCyclotomicClosure θ.field σ.val :=
  R.closure_inertia_fixes_unramified_field p P θ.field (lower_field_le N θ X R)
    he σ.val (OrdinaryInertiaReturnHom.inertia_mem N θ X R P σ)

/-- Inertia fixes actual quotient linear characters also for a noncyclic
quotient, using its exponent rather than its cardinality. -/
theorem quotient_lines_fixed
    (hp : p.Coprime (Monoid.exponent (G ⧸ N)))
    (σ : OrdinaryInertiaReturnHom.inertia N θ X R P) (ℓ : G ⧸ N →* ℂˣ) :
    LinearCharacterGalois.coefficient σ.val ℓ = ℓ :=
  R.closure_inertia_fixes_quotient_line p P N hp σ.val
    (OrdinaryInertiaReturnHom.inertia_mem N θ X R P σ) ℓ

variable [IsCyclic (G ⧸ N)]

theorem quotient_roots_fixed (hp : p.Coprime (Nat.card (G ⧸ N)))
    (σ : OrdinaryInertiaReturnHom.inertia N θ X R P)
    (z : cyclotomicClosure) (hz : z ^ Nat.card (G ⧸ N) = 1) : σ.val z = z :=
  R.closure_inertia_fixes_cyclic_quotient_roots p P N hp σ.val
    (OrdinaryInertiaReturnHom.inertia_mem N θ X R P σ) z hz

/-- The actual inertia return homomorphism has no coefficient-fixedness
premise: both fixedness requirements follow from the stated arithmetic. -/
def hom (hG : BrauerRealisationInput G)
    (he : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 θ.field) = 1)
    (hp : p.Coprime (Nat.card (G ⧸ N))) :
    OrdinaryInertiaReturnHom.inertia N θ X R P →* (G ⧸ N →* ℂˣ) :=
  OrdinaryInertiaReturnHom.hom N θ X R P (lower_fixed N θ X R p P he) hG
    (quotient_roots_fixed N θ X R p P hp)

theorem hom_return (hG : BrauerRealisationInput G)
    (he : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 θ.field) = 1)
    (hp : p.Coprime (Nat.card (G ⧸ N)))
    (σ : OrdinaryInertiaReturnHom.inertia N θ X R P) :
    Irr.galoisConjugate hG σ.val X.val =
      X.val.twist ((hom N θ X R p P hG he hp σ).comp (QuotientGroup.mk' N)) :=
  OrdinaryInertiaReturnHom.return_eq N θ X R P (lower_fixed N θ X R p P he) hG
    (quotient_roots_fixed N θ X R p P hp) σ

end Feit.OrdinaryInertiaReturnArithmetic
