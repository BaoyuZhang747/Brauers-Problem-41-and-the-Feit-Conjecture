import Feit.ModularCyclicTwistFixedness
import Feit.CharacterTypes

/-!
# Actual selftwists over a cyclic normal quotient

The forward inertia obstruction is already proved at the module level.
The converse follows from the constructed inertia induction presentation and
the actual scalar-twist induction equivalence.  The ordinary endpoint uses
literal irreducible characters and their actual nonzero constituent pairing.
No Clifford presentation or selftwist criterion is supplied as an input.
-/

noncomputable section
namespace Feit.CyclicOrdinarySelfTwistsR3

open Representation WreathTensor

section Modules

variable {K G V W : Type*} [Field K] [IsAlgClosed K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  (σ : Representation K G V) [IsIrreducible σ]
  (ρ : Representation K N W) [IsIrreducible ρ]

/-- Triviality on the exact inertia subgroup constructs a returning equivalence. -/
theorem equiv_of_line_trivial_on_inertia
    (hAbove : ∃ f : IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0)
    (ℓ : G →* Kˣ)
    (hℓ : ℓ.comp (NormalRepresentationInertia.inertia N ρ).subtype = 1) :
    Nonempty (Equiv σ (scalarTwist ℓ σ)) := by
  obtain ⟨S, hS, hI, _, ⟨eInd⟩, _⟩ :=
    ModularCyclicCliffordClassification.exists_inertia_extension_induction N σ ρ hAbove
  let : IsSimpleModule (MonoidAlgebra K N) S := hS
  let I := ModularInertiaComponent.inertia N σ S
  let R := ModularInertiaComponent.representation N σ S
  have hline : ℓ.comp I.subtype = 1 := by
    change ℓ.comp (ModularInertiaComponent.inertia N σ S).subtype = 1
    rw [hI]
    exact hℓ
  have hR : scalarTwist (ℓ.comp I.subtype) R = R := by
    ext g v
    simp [scalarTwist_apply, hline]
  have E := InductionScalarTwist.inductionEquiv I R ℓ
  rw [hR] at E
  exact ⟨eInd.symm.trans (E.trans (InductionScalarTwist.mapEquiv ℓ eInd))⟩

/-- Both directions use genuine intertwining equivalences. -/
theorem equiv_twist_iff
    (hAbove : ∃ f : IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0)
    (ℓ : G →* Kˣ) (hKill : ∀ n : N, ℓ n = 1) :
    Nonempty (Equiv σ (scalarTwist ℓ σ)) ↔
      ℓ.comp (NormalRepresentationInertia.inertia N ρ).subtype = 1 := by
  constructor
  · rintro ⟨E⟩
    exact ModularCyclicTwistFixedness.line_trivial_on_inertia_of_equiv
      N σ ρ hAbove ℓ hKill E
  · exact equiv_of_line_trivial_on_inertia N σ ρ hAbove ℓ

end Modules

variable {G : Type*} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  (χ : Irr G) (θ : Irr N)

/-- The inertia subgroup is attached to the actual chosen normal constituent. -/
abbrev inertia : Subgroup G :=
  NormalRepresentationInertia.inertia N θ.realization.representation

/-- Ordinary selftwists are precisely lines trivial on the constituent inertia. -/
theorem twist_eq_iff
    (hAbove : Irr.LiesAbove N.subtype θ χ)
    (ℓ : G →* ℂˣ) (hKill : ∀ n : N, ℓ n = 1) :
    χ.twist ℓ = χ ↔ ℓ.comp (inertia N θ).subtype = 1 := by
  let : IsIrreducible χ.realization.representation := χ.realization.irreducible
  let : IsIrreducible θ.realization.representation := θ.realization.irreducible
  let : IsIrreducible (scalarTwist ℓ χ.realization.representation) :=
    (scalarTwist_irreducible_iff ℓ _).mpr inferInstance
  have hA := (Irr.liesAbove_iff_nonzero_intertwiner N.subtype θ χ).mp hAbove
  have hchar : (scalarTwist ℓ χ.realization.representation).character =
      (χ.twist ℓ : G → ℂ) := rfl
  constructor
  · intro heq
    apply (equiv_twist_iff N χ.realization.representation
      θ.realization.representation hA ℓ hKill).mp
    apply nonempty_representationEquiv_of_character_eq
    rw [hchar, heq]
    exact χ.realization_character
  · intro heq
    obtain ⟨E⟩ := (equiv_twist_iff N χ.realization.representation
      θ.realization.representation hA ℓ hKill).mpr heq
    apply Irr.ext
    intro g
    have h := congrFun (Representation.char_iso E) g
    rw [hchar] at h
    change χ.realization.character g = _ at h
    rw [Irr.realization_character] at h
    exact h.symm

/-- The criterion for actual quotient-linear characters, with normal triviality derived. -/
theorem quotient_twist_eq_iff (hAbove : Irr.LiesAbove N.subtype θ χ)
    (ℓ : G ⧸ N →* ℂˣ) :
    χ.twist (ℓ.comp (QuotientGroup.mk' N)) = χ ↔
      (ℓ.comp (QuotientGroup.mk' N)).comp (inertia N θ).subtype = 1 := by
  apply twist_eq_iff N χ θ hAbove
  intro n
  change ℓ (QuotientGroup.mk' N (n : G)) = 1
  rw [show QuotientGroup.mk' N (n : G) = 1 from
    (QuotientGroup.eq_one_iff _).mpr n.property, map_one]

end Feit.CyclicOrdinarySelfTwistsR3
