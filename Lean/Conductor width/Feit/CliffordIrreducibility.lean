import Feit.CliffordHomUnits
import Feit.IsotypicCharacter

/-!
# Irreducibility of the constructed Clifford multiplicity action

Projective irreducibility means literally that the nonzero vector space has
no proper nonzero linear subspace preserved by every projective operator.
For the constructed quotient action, irreducibility follows from ordinary
irreducibility and the proved evaluation isomorphism, not from a presumed
Clifford bijection or tensor irreducibility input.
-/

noncomputable section
open scoped TensorProduct

namespace Feit

/-- Literal projective irreducibility for actual invertible linear operators. -/
def IsProjectivelyIrreducible {K Q M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (B : Q → (Module.End K M)ˣ) : Prop :=
  Nontrivial M ∧ ∀ T : Submodule K M,
    (∀ (q : Q) (m : M), m ∈ T → (B q : Module.End K M) m ∈ T) → T = ⊥ ∨ T = ⊤

namespace CliffordHom.Extension

variable {G V W : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {N : Subgroup G} [N.Normal] {ρ : Representation ℂ N V}
  (P : CliffordHom.Extension N ρ) (σ : Representation ℂ G W)

/-- Evaluation restricted to a genuine linear subspace of the multiplicity space. -/
def subspaceEvaluation (T : Submodule ℂ (Multiplicity (ρ := ρ) σ)) :
    T ⊗[ℂ] V →ₗ[ℂ] W :=
  (isotypicEvaluation ρ (σ.comp N.subtype)).comp
    (TensorProduct.map T.subtype (LinearMap.id : V →ₗ[ℂ] V))

@[simp] theorem subspaceEvaluation_tmul (T : Submodule ℂ (Multiplicity (ρ := ρ) σ))
    (f : T) (v : V) : subspaceEvaluation σ T (f ⊗ₜ[ℂ] v) =
      (f : Multiplicity (ρ := ρ) σ) v := rfl

variable (T : Submodule ℂ (Multiplicity (ρ := ρ) σ))
variable (hT : ∀ (q : G ⧸ N) (f : Multiplicity (ρ := ρ) σ),
  f ∈ T → (P.quotientUnit σ q : Module.End ℂ _) f ∈ T)

include hT in
/-- Stability for the quotient operators gives stability for the literal action. -/
theorem action_mem_subspace (g : G) (f : T) :
    P.action σ g (f : Multiplicity (ρ := ρ) σ) ∈ T := by
  have hm := hT (QuotientGroup.mk' N g) f f.property
  change P.quotientAction σ (QuotientGroup.mk' N g) (f : Multiplicity (ρ := ρ) σ) ∈ T at hm
  rw [P.quotientAction_mk] at hm
  exact hm

/-- The actual restricted multiplicity-space operator. -/
def subspaceAction (g : G) : Module.End ℂ T where
  toFun f := ⟨P.action σ g f, P.action_mem_subspace σ T hT g f⟩
  map_add' f k := Subtype.ext (map_add (P.action σ g) f.val k.val)
  map_smul' a f := Subtype.ext (map_smul (P.action σ g) a f.val)

/-- Restricted evaluation is equivariant for every tensor. -/
theorem subspaceEvaluation_equivariant (g : G) (t : T ⊗[ℂ] V) :
    subspaceEvaluation σ T
      (TensorProduct.map (P.subspaceAction σ T hT g) (P.projective g).toLinearMap t) =
      σ g (subspaceEvaluation σ T t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f v =>
    change P.action σ g (f : Multiplicity (ρ := ρ) σ) (P.projective g v) =
      σ g ((f : Multiplicity (ρ := ρ) σ) v)
    exact P.evaluation_equivariant σ g f v
  | add x y hx hy => simp [hx, hy]

/-- The evaluated subspace is a subrepresentation of the full ordinary group. -/
def subspaceEvaluationImage : Subrepresentation σ where
  toSubmodule := LinearMap.range (subspaceEvaluation σ T)
  apply_mem_toSubmodule g := by
    rintro w ⟨t, rfl⟩
    exact ⟨TensorProduct.map (P.subspaceAction σ T hT g) (P.projective g).toLinearMap t,
      P.subspaceEvaluation_equivariant σ T hT g t⟩

theorem subspaceEvaluationImage_ne_bot (hT0 : T ≠ ⊥) :
    P.subspaceEvaluationImage σ T hT ≠ ⊥ := by
  intro hbot
  apply hT0
  apply bot_unique
  intro f hf
  change f = 0
  ext v
  have hmem : f v ∈ P.subspaceEvaluationImage σ T hT :=
    ⟨(⟨f, hf⟩ : T) ⊗ₜ[ℂ] v, rfl⟩
  rw [hbot] at hmem
  exact hmem

include hT in
/-- A nonzero invariant multiplicity subspace evaluates onto an irreducible W. -/
theorem subspaceEvaluation_surjective [Representation.IsIrreducible σ] (hT0 : T ≠ ⊥) :
    Function.Surjective (subspaceEvaluation σ T) := by
  have htop : P.subspaceEvaluationImage σ T hT = ⊤ :=
    (eq_bot_or_eq_top (P.subspaceEvaluationImage σ T hT)).resolve_left
      (P.subspaceEvaluationImage_ne_bot σ T hT hT0)
  intro w
  have hmem : w ∈ P.subspaceEvaluationImage σ T hT := by rw [htop]; trivial
  exact hmem

/-- The constructed inverse parameter of an irreducible ordinary module is
projectively irreducible in the literal invariant-subspace sense. -/
theorem quotientUnit_irreducible [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible σ]
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    IsProjectivelyIrreducible (P.quotientUnit σ) := by
  constructor
  · obtain ⟨f, hf⟩ := hAbove
    exact ⟨⟨f, 0, hf⟩⟩
  · intro T hT
    by_cases hT0 : T = ⊥
    · exact Or.inl hT0
    · right
      have hsurj := P.subspaceEvaluation_surjective σ T hT hT0
      have hdim := LinearMap.finrank_le_finrank_of_surjective hsurj
      rw [Module.finrank_tensorProduct] at hdim
      have hfull := (LinearEquiv.ofBijective
        (isotypicEvaluation ρ (σ.comp N.subtype)) (P.evaluation_bijective σ hAbove)).finrank_eq
      rw [Module.finrank_tensorProduct] at hfull
      have hpos : 0 < Module.finrank ℂ V := by
        rw [← ρ.asModuleEquiv.finrank_eq]
        haveI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) ρ.asModule
        exact Module.finrank_pos
      rw [← hfull] at hdim
      have hle : Module.finrank ℂ (Multiplicity (ρ := ρ) σ) ≤ Module.finrank ℂ T :=
        Nat.le_of_mul_le_mul_right hdim hpos
      exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le T) hle)

end CliffordHom.Extension
end Feit
