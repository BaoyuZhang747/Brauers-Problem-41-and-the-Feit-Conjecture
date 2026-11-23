import Feit.ModularCliffordEvaluation

/-!
# Projective simplicity of the actual modular Clifford Hom action

An invariant Hom subspace evaluates to an ambient subrepresentation. Its
nonzero image must be the full simple module. The derived bijective full
evaluation then forces the Hom subspace to be the entire multiplicity space.
The argument is over any algebraically closed field and uses no Maschke or
ordinary-character hypothesis.
-/

noncomputable section
namespace Feit.ModularCliffordIrreducibility

open scoped TensorProduct
open CliffordHom.Extension ModularIsotypicEvaluation

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N V}
  (P : CliffordHom.Extension N ρ) (σ : Representation K G W)

def subspaceEvaluation (T : Submodule K (Multiplicity (ρ := ρ) σ)) :
    T ⊗[K] V →ₗ[K] W :=
  (evaluation ρ (σ.comp N.subtype)).comp
    (TensorProduct.map T.subtype (LinearMap.id : V →ₗ[K] V))

omit [N.Normal] in
@[simp] theorem subspaceEvaluation_tmul (T : Submodule K (Multiplicity (ρ := ρ) σ))
    (f : T) (v : V) : subspaceEvaluation σ T (f ⊗ₜ[K] v) =
      (f : Multiplicity (ρ := ρ) σ) v := rfl

variable (T : Submodule K (Multiplicity (ρ := ρ) σ))
variable (hT : ∀ (q : G ⧸ N) (f : Multiplicity (ρ := ρ) σ),
  f ∈ T → (P.quotientUnit σ q : Module.End K _) f ∈ T)

include hT in
theorem action_mem_subspace (g : G) (f : T) :
    P.action σ g (f : Multiplicity (ρ := ρ) σ) ∈ T := by
  have hm := hT (QuotientGroup.mk' N g) f f.property
  change P.quotientAction σ (QuotientGroup.mk' N g) (f : Multiplicity (ρ := ρ) σ) ∈ T at hm
  rw [P.quotientAction_mk] at hm
  exact hm

def subspaceAction (g : G) : Module.End K T where
  toFun f := ⟨P.action σ g f, action_mem_subspace P σ T hT g f⟩
  map_add' f k := Subtype.ext (map_add (P.action σ g) f.val k.val)
  map_smul' a f := Subtype.ext (map_smul (P.action σ g) a f.val)

theorem subspaceEvaluation_equivariant (g : G) (t : T ⊗[K] V) :
    subspaceEvaluation σ T
      (TensorProduct.map (subspaceAction P σ T hT g) (P.projective g).toLinearMap t) =
      σ g (subspaceEvaluation σ T t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f v => exact P.evaluation_equivariant σ g f v
  | add x y hx hy => simp [hx, hy]

def subspaceEvaluationImage : Subrepresentation σ where
  toSubmodule := LinearMap.range (subspaceEvaluation σ T)
  apply_mem_toSubmodule g := by
    rintro w ⟨t, rfl⟩
    exact ⟨TensorProduct.map (subspaceAction P σ T hT g) (P.projective g).toLinearMap t,
      subspaceEvaluation_equivariant P σ T hT g t⟩

theorem subspaceEvaluationImage_ne_bot (hT0 : T ≠ ⊥) :
    subspaceEvaluationImage P σ T hT ≠ ⊥ := by
  intro hbot
  apply hT0
  apply bot_unique
  intro f hf
  change f = 0
  ext v
  have hmem : f v ∈ subspaceEvaluationImage P σ T hT :=
    ⟨(⟨f, hf⟩ : T) ⊗ₜ[K] v, rfl⟩
  rw [hbot] at hmem
  exact hmem

include hT in
theorem subspaceEvaluation_surjective [Representation.IsIrreducible σ] (hT0 : T ≠ ⊥) :
    Function.Surjective (subspaceEvaluation σ T) := by
  have htop : subspaceEvaluationImage P σ T hT = ⊤ :=
    (eq_bot_or_eq_top (subspaceEvaluationImage P σ T hT)).resolve_left
      (subspaceEvaluationImage_ne_bot P σ T hT hT0)
  intro w
  have hm : w ∈ subspaceEvaluationImage P σ T hT := by rw [htop]; trivial
  exact hm

/-- The actual quotient Hom operators are projectively irreducible. -/
theorem quotientUnit_irreducible [IsAlgClosed K]
    [FiniteDimensional K V] [FiniteDimensional K W]
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    Nontrivial (Multiplicity (ρ := ρ) σ) ∧
      ∀ T : Submodule K (Multiplicity (ρ := ρ) σ),
        (∀ (q : G ⧸ N) (f : Multiplicity (ρ := ρ) σ),
          f ∈ T → (P.quotientUnit σ q : Module.End K _) f ∈ T) → T = ⊥ ∨ T = ⊤ := by
  constructor
  · obtain ⟨f, hf⟩ := hAbove
    exact ⟨⟨f, 0, hf⟩⟩
  · intro T hT
    by_cases hT0 : T = ⊥
    · exact Or.inl hT0
    · right
      have hsurj := subspaceEvaluation_surjective P σ T hT hT0
      have hdim := LinearMap.finrank_le_finrank_of_surjective hsurj
      rw [Module.finrank_tensorProduct] at hdim
      have hfull := (LinearEquiv.ofBijective
        (evaluation ρ (σ.comp N.subtype))
        (ModularCliffordEvaluation.evaluation_bijective P σ hAbove)).finrank_eq
      rw [Module.finrank_tensorProduct] at hfull
      have hpos : 0 < Module.finrank K V := by
        rw [← ρ.asModuleEquiv.finrank_eq]
        let : Nontrivial ρ.asModule :=
          IsSimpleModule.nontrivial (MonoidAlgebra K N) ρ.asModule
        exact Module.finrank_pos
      rw [← hfull] at hdim
      have hle : Module.finrank K (Multiplicity (ρ := ρ) σ) ≤ Module.finrank K T :=
        Nat.le_of_mul_le_mul_right hdim hpos
      exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le T) hle)

end Feit.ModularCliffordIrreducibility
