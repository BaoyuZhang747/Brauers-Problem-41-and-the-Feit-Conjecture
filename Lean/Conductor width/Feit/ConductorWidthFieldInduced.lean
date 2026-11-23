import Feit.ConductorWidthFieldOrbit
import Feit.InducedRepresentation
import Feit.LinearCharacters

/-! Literal induction of the orbit model from its cyclic base line. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth.FieldOrbit
variable {N H : Type*} [Group N] [Group H]
  (a : H →* MulAut N) (ell : N →* ℂˣ)

def base : Subgroup (Extension a) := (SemidirectProduct.rightHom : Extension a →* H).ker

theorem base_right (n : base a) : n.val.right = 1 := n.property

def baseLine : base a →* ℂˣ where
  toFun n := ell n.val.left
  map_one' := map_one ell
  map_mul' n m := by
    change ell (n.val.left * a n.val.right m.val.left) = _
    rw [base_right a n, map_one, MulAut.one_apply, map_mul]

theorem baseLine_faithful (hell : Function.Injective ell) : Function.Injective (baseLine a ell) := by
  intro n m he
  apply Subtype.ext
  apply SemidirectProduct.ext
  · exact hell he
  · rw [base_right, base_right]

def lineRepresentation : Representation ℂ (base a) ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp ((Units.coeHom ℂ).comp (baseLine a ell))

theorem base_at_one (n : base a) (v : H → ℂ) :
    representation a ell n.val v 1 = lineRepresentation a ell n (v 1) := by
  simp only [representation_apply, inv_one, map_one, MulAut.one_apply,
    base_right, one_mul]
  rfl

def toCoind : (H → ℂ) →ₗ[ℂ]
    Representation.coindV (base a).subtype (lineRepresentation a ell) where
  toFun v := ⟨fun g => representation a ell g v 1, by
    intro n g
    change representation a ell (n.val * g) v 1 = _
    rw [map_mul, Module.End.mul_apply]
    exact base_at_one a ell n _⟩
  map_add' v w := by
    apply Subtype.ext
    funext g
    exact congrFun (map_add (representation a ell g) v w) 1
  map_smul' r v := by
    apply Subtype.ext
    funext g
    exact congrFun (map_smul (representation a ell g) r v) 1

def fromCoind : Representation.coindV (base a).subtype (lineRepresentation a ell) →ₗ[ℂ]
    (H → ℂ) where
  toFun f i := f.val (SemidirectProduct.inr i⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem from_to (v : H → ℂ) : fromCoind a ell (toCoind a ell v) = v := by
  ext i
  change representation a ell (SemidirectProduct.inr i⁻¹) v 1 = v i
  simp

def baseElement (n : N) : base a := ⟨SemidirectProduct.inl n, by rfl⟩

theorem to_from (f : Representation.coindV (base a).subtype (lineRepresentation a ell)) :
    toCoind a ell (fromCoind a ell f) = f := by
  apply Subtype.ext
  funext g
  have hf := f.property (baseElement a g.left) (SemidirectProduct.inr g.right)
  change f.val (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right) =
    (ell g.left : ℂ) * f.val (SemidirectProduct.inr g.right) at hf
  rw [SemidirectProduct.inl_left_mul_inr_right] at hf
  change (ell (a (1 : H)⁻¹ g.left) : ℂ) *
    f.val (SemidirectProduct.inr (g.right⁻¹ * 1)⁻¹) = f.val g
  simpa only [inv_one, map_one, MulAut.one_apply, mul_one, inv_inv] using hf.symm

def coindLinearEquiv : (H → ℂ) ≃ₗ[ℂ]
    Representation.coindV (base a).subtype (lineRepresentation a ell) where
  __ := toCoind a ell
  invFun := fromCoind a ell
  left_inv := from_to a ell
  right_inv := to_from a ell

def coindEquiv : (representation a ell).Equiv
    (Representation.coind (base a).subtype (lineRepresentation a ell)) :=
  Representation.Equiv.mk (coindLinearEquiv a ell) fun g => by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    change representation a ell x (representation a ell g v) 1 =
      representation a ell (x * g) v 1
    rw [map_mul, Module.End.mul_apply]

theorem lineRepresentation_character : (lineRepresentation a ell).character =
    fun n => (baseLine a ell n : ℂ) := by
  funext n
  change LinearMap.trace ℂ ℂ ((baseLine a ell n : ℂ) • (1 : Module.End ℂ ℂ)) = _
  simp

variable [Finite N] [Fintype H]
local instance extensionFinite : Finite (Extension a) :=
  Finite.of_equiv (N × H) SemidirectProduct.equivProd.symm

theorem character_induced : (representation a ell).character =
    inducedCharacterFunction (base a) (fun n => (baseLine a ell n : ℂ)) := by
  letI := Fintype.ofFinite (Extension a)
  rw [← lineRepresentation_character]
  exact (Representation.char_iso (coindEquiv a ell)).trans
    (coind_character_eq_inducedCharacterFunction _ _)

theorem character_induced_faithful_line (hell : Function.Injective ell) :
    ∃ ψ : OrdinaryIrreducibleCharacter (base a), ψ.degree = 1 ∧
      Function.Injective ψ.character ∧
      (representation a ell).character = inducedCharacterFunction (base a) ψ.character := by
  refine ⟨OrdinaryIrreducibleCharacter.ofLinearCharacter (baseLine a ell), rfl, ?_, ?_⟩
  · intro n m he
    apply baseLine_faithful a ell hell
    apply Units.ext
    simpa only [OrdinaryIrreducibleCharacter.ofLinearCharacter_character] using he
  · have heq : (OrdinaryIrreducibleCharacter.ofLinearCharacter (baseLine a ell)).character =
        fun n => (baseLine a ell n : ℂ) :=
      funext fun n => OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ n
    rw [heq]
    exact character_induced a ell

end Feit.ConductorWidth.FieldOrbit
