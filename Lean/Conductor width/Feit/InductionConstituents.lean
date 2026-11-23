import Feit.InductionIrreducibility
import Feit.IsotypicEvaluation

/-!
# Actual constituent maps through restriction and induction

Nonzero maps compose through an irreducible intermediate representation.
Mathlib's coinduction map is pointwise application of the original intertwiner,
so it preserves injections. Frobenius reciprocity and the proved coinduction
trace identify constituents of an actual induced character. No Clifford
correspondence or character-containment implication is an input here.
-/

noncomputable section
namespace Feit

section Towers

variable {K N H G E V W : Type*} [Field K] [Group N] [Group H] [Group G]
  [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  (ρ : Representation K N E) (σ : Representation K H V)
  (τ : Representation K G W) (j : N →* H) (k : H →* G)

/-- The composite is an actual intertwiner along the composite acting-group map. -/
def intertwinerAlongComp
    (f : Representation.IntertwiningMap ρ (σ.comp j))
    (g : Representation.IntertwiningMap σ (τ.comp k)) :
    Representation.IntertwiningMap ρ (τ.comp (k.comp j)) where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  isIntertwining' n := by
    ext v
    change g (f (ρ n v)) = τ (k (j n)) (g (f v))
    rw [f.isIntertwining]
    exact Representation.IntertwiningMap.isIntertwining σ (τ.comp k) g (j n) (f v)

/-- A nonzero map from an irreducible intermediate is injective, so the
composite of these two actual constituent maps is nonzero. -/
theorem nonzero_intertwiner_trans [Representation.IsIrreducible σ]
    (hρ : ∃ f : Representation.IntertwiningMap ρ (σ.comp j), f ≠ 0)
    (hσ : ∃ g : Representation.IntertwiningMap σ (τ.comp k), g ≠ 0) :
    ∃ f : Representation.IntertwiningMap ρ (τ.comp (k.comp j)), f ≠ 0 := by
  obtain ⟨f, hf⟩ := hρ
  obtain ⟨g, hg⟩ := hσ
  have hi := (Representation.IsIrreducible.injective_or_eq_zero g).resolve_right hg
  refine ⟨intertwinerAlongComp ρ σ τ j k f g, ?_⟩
  intro hz
  apply hf
  ext v
  apply hi
  have hh := congrArg (fun a : Representation.IntertwiningMap ρ (τ.comp (k.comp j)) => a v) hz
  simpa [intertwinerAlongComp] using hh

end Towers

namespace Irr

variable {N H G : Type*} [Group N] [Group H] [Group G] [Finite N] [Finite H]

theorem liesAbove_trans (j : N →* H) (k : H →* G)
    (θ : Irr N) (η : Irr H) (χ : Irr G)
    (hθη : LiesAbove j θ η) (hηχ : LiesAbove k η χ) :
    LiesAbove (k.comp j) θ χ := by
  let : Representation.IsIrreducible η.realization.representation := η.realization.irreducible
  apply (liesAbove_iff_nonzero_intertwiner (k.comp j) θ χ).mpr
  exact nonzero_intertwiner_trans θ.realization.representation η.realization.representation
    χ.realization.representation j k
    ((liesAbove_iff_nonzero_intertwiner j θ η).mp hθη)
    ((liesAbove_iff_nonzero_intertwiner k η χ).mp hηχ)

end Irr

section CoinductionMaps

variable {K H G V W : Type*} [Field K] [Group H] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (j : H →* G) (ρ : Representation K H V) (σ : Representation K H W)

/-- Coinduction preserves the injectivity of the actual pointwise map. -/
theorem coindMap_injective (f : Representation.IntertwiningMap ρ σ)
    (hf : Function.Injective f) : Function.Injective (Representation.coindMap j f) := by
  intro x y h
  apply Subtype.ext
  funext g
  apply hf
  exact congrArg (fun z : Representation.coindV j σ => z.val g) h

theorem coindMap_ne_zero_of_injective [Nontrivial (Representation.coindV j ρ)]
    (f : Representation.IntertwiningMap ρ σ) (hf : Function.Injective f) :
    Representation.coindMap j f ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : Representation.coindV j ρ)
  intro hz
  apply hx
  apply coindMap_injective j ρ σ f hf
  rw [hz]
  rfl

end CoinductionMaps

section FiniteInduction

variable {G V W : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Inversion in the finite group makes this bilinear trace pairing symmetric. -/
theorem characterInnerProduct_comm (f g : G → ℂ) :
    characterInnerProduct f g = characterInnerProduct g f := by
  classical
  unfold characterInnerProduct
  rw [Subsingleton.elim (Fintype.ofFinite G) (inferInstance : Fintype G)]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) (fun x => g x * f x⁻¹)
    (fun x => f x * g x⁻¹) (fun x => by simp [mul_comm])

/-- Frobenius reciprocity in the constituent direction, for an actual
ordinary irreducible affording the literal induction sum. The target may be reducible. -/
theorem nonzeroHom_induced_iff (H : Subgroup G)
    (ρ : OrdinaryIrreducibleCharacter H) (η : OrdinaryIrreducibleCharacter G)
    (hη : η.character = inducedCharacterFunction H ρ.character)
    (σ : Representation ℂ G W) :
    (∃ f : Representation.IntertwiningMap ρ.representation (σ.comp H.subtype), f ≠ 0) ↔
      (∃ f : Representation.IntertwiningMap η.representation σ, f ≠ 0) := by
  let : Fintype H := Fintype.ofFinite H
  have hp : characterInnerProduct ρ.character (Representation.character (σ.comp H.subtype)) =
      characterInnerProduct η.character σ.character := by
    calc
      _ = characterInnerProduct (Representation.character (σ.comp H.subtype)) ρ.character :=
        characterInnerProduct_comm _ _
      _ = (Module.finrank ℂ (Representation.IntertwiningMap (σ.comp H.subtype) ρ.representation) : ℂ) :=
        characterInnerProduct_eq_finrank _ _
      _ = (Module.finrank ℂ (Representation.IntertwiningMap σ
          (Representation.coind H.subtype ρ.representation)) : ℂ) :=
        congrArg (fun n : ℕ => (n : ℂ)) (coindFrobeniusEquiv H ρ.representation σ).finrank_eq
      _ = characterInnerProduct σ.character
          (Representation.coind H.subtype ρ.representation).character :=
        (characterInnerProduct_eq_finrank _ _).symm
      _ = characterInnerProduct σ.character η.character := by
        rw [coind_character_eq_inducedCharacterFunction]
        exact congrArg (characterInnerProduct σ.character) hη.symm
      _ = _ := characterInnerProduct_comm _ _
  rw [← characterInnerProduct_ne_zero_iff_nonzero_intertwiner,
    ← characterInnerProduct_ne_zero_iff_nonzero_intertwiner]
  change (characterInnerProduct ρ.character (Representation.character (σ.comp H.subtype)) ≠ 0) ↔
    (characterInnerProduct η.character σ.character ≠ 0)
  rw [hp]

/-- An injective constituent map induces an actual nonzero map. If its
induction is simple and the target induction is homogeneous, the prescribed
simple induced character equals that homogeneous constituent. -/
theorem induced_character_eq_of_injective_constituent (H : Subgroup G)
    (ρ : Representation ℂ H V) (σ : Representation ℂ H W)
    (χ τ : OrdinaryIrreducibleCharacter G) (m : ℕ)
    (hχ : χ.character = inducedCharacterFunction H ρ.character)
    (hσ : inducedCharacterFunction H σ.character = fun g => (m : ℂ) * τ.character g)
    (f : Representation.IntertwiningMap ρ σ) (hf : Function.Injective f) :
    χ.character = τ.character := by
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  let : Representation.IsIrreducible τ.representation := τ.irreducible
  let : Nonempty (Fin χ.dimension) := Fin.pos_iff_nonempty.mp χ.degree_pos
  obtain ⟨E⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    χ.representation (Representation.coind H.subtype ρ)
    (hχ.trans (coind_character_eq_inducedCharacterFunction H ρ).symm)
  let F := (Representation.coindMap H.subtype f).comp E.toIntertwiningMap
  have hF : F ≠ 0 := by
    have hi : Function.Injective F := (coindMap_injective H.subtype ρ σ f hf).comp E.injective
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin χ.dimension → ℂ)
    intro hz
    apply hv
    apply hi
    rw [hz]
    rfl
  obtain ⟨A⟩ := simple_constituent_equiv_of_character_multiple τ.representation
    (Representation.coind H.subtype σ) χ.representation m
    ((coind_character_eq_inducedCharacterFunction H σ).trans hσ) F hF
  exact Representation.char_iso A

end FiniteInduction
end Feit
