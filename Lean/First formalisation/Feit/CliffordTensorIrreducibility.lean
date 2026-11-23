import Feit.CliffordIrreducibility
import Feit.ParameterMultiplicity
import Feit.SemisimpleEndomorphisms

/-!
# Converse Clifford irreducibility for an arbitrary actual parameter

An ordinary tensor endomorphism acts by postcomposition on the genuine
normal-group Hom space. The canonical multiplicity equivalence transfers it
to an endomorphism of the given parameter, commuting with every quotient
operator. Literal projective irreducibility forces its range to be zero or
the whole space. Pure tensors transfer this conclusion back, and explicit
Maschke projections prove ordinary tensor irreducibility.
-/

noncomputable section
open scoped TensorProduct

namespace Feit.CliffordHom

section Postcomposition

variable {G E W : Type*} [Group G]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
  {N : Subgroup G} [N.Normal] {ρ : Representation ℂ N E}
  (P : Extension N ρ) (σ : Representation ℂ G W)

/-- Actual postcomposition by a full-group intertwiner preserves normal intertwiners. -/
def homPostcompose (A : Representation.IntertwiningMap σ σ) :
    Module.End ℂ (Extension.Multiplicity (ρ := ρ) σ) where
  toFun h :=
    { toLinearMap := A.toLinearMap.comp h.toLinearMap
      isIntertwining' n := by
        ext v
        change A (h (ρ n v)) = σ (n : G) (A (h v))
        rw [h.isIntertwining]
        exact Representation.IntertwiningMap.isIntertwining σ σ A (n : G) (h v) }
  map_add' h k := by ext v; exact map_add A (h v) (k v)
  map_smul' a h := by ext v; exact map_smul A a (h v)

omit [N.Normal] in
@[simp] theorem homPostcompose_apply (A : Representation.IntertwiningMap σ σ)
    (h : Extension.Multiplicity (ρ := ρ) σ) (v : E) :
    homPostcompose σ A h v = A (h v) := rfl

theorem homPostcompose_action (A : Representation.IntertwiningMap σ σ)
    (g : G) (h : Extension.Multiplicity (ρ := ρ) σ) :
    homPostcompose σ A (P.action σ g h) = P.action σ g (homPostcompose σ A h) := by
  ext v
  change A (σ g (h ((P.projective g).symm v))) =
    σ g (A (h ((P.projective g).symm v)))
  exact Representation.IntertwiningMap.isIntertwining σ σ A g _

theorem homPostcompose_quotientAction (A : Representation.IntertwiningMap σ σ)
    (q : G ⧸ N) (h : Extension.Multiplicity (ρ := ρ) σ) :
    homPostcompose σ A (P.quotientAction σ q h) =
      P.quotientAction σ q (homPostcompose σ A h) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  rw [P.quotientAction_mk]
  exact homPostcompose_action P σ A g h

end Postcomposition

namespace InverseParameter

variable {G E M : Type*} [Group G] [Finite G]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  {N : Subgroup G} [N.Normal] {ρ : Representation ℂ N E}
  [Representation.IsIrreducible ρ]
  {P : Extension N ρ} (B : InverseParameter P M)

/-- An actual tensor endomorphism induces an endomorphism of the original parameter. -/
def parameterEnd (A : Representation.IntertwiningMap B.tensorRepresentation B.tensorRepresentation) :
    Module.End ℂ M :=
  B.multiplicityEquiv.symm.toLinearMap.comp
    ((homPostcompose B.tensorRepresentation A).comp B.multiplicityEquiv.toLinearMap)

theorem multiplicityEquiv_parameterEnd
    (A : Representation.IntertwiningMap B.tensorRepresentation B.tensorRepresentation) (m : M) :
    B.multiplicityEquiv (B.parameterEnd A m) =
      homPostcompose B.tensorRepresentation A (B.multiplicityEquiv m) := by
  exact B.multiplicityEquiv.apply_symm_apply _

/-- The induced endomorphism commutes with every actual parameter operator. -/
theorem parameterEnd_commutes
    (A : Representation.IntertwiningMap B.tensorRepresentation B.tensorRepresentation)
    (q : G ⧸ N) (m : M) :
    B.parameterEnd A ((B.operators q : Module.End ℂ M) m) =
      (B.operators q : Module.End ℂ M) (B.parameterEnd A m) := by
  apply B.multiplicityEquiv.injective
  rw [B.multiplicityEquiv_parameterEnd, ← B.multiplicityEquiv_quotientAction]
  rw [homPostcompose_quotientAction, ← B.multiplicityEquiv_parameterEnd,
    B.multiplicityEquiv_quotientAction]

/-- The original tensor endomorphism is recovered on every pure tensor. -/
theorem endomorphism_tmul
    (A : Representation.IntertwiningMap B.tensorRepresentation B.tensorRepresentation)
    (m : M) (e : E) : A (m ⊗ₜ[ℂ] e) = B.parameterEnd A m ⊗ₜ[ℂ] e := by
  have h := congrArg (fun f : Extension.Multiplicity (ρ := ρ) B.tensorRepresentation => f e)
    (B.multiplicityEquiv_parameterEnd A m)
  exact h.symm

/-- Projective irreducibility makes every ordinary tensor endomorphism zero or onto. -/
theorem endomorphism_zero_or_surjective (hB : IsProjectivelyIrreducible B.operators)
    (A : Representation.IntertwiningMap B.tensorRepresentation B.tensorRepresentation) :
    A = 0 ∨ Function.Surjective A := by
  have hstable : ∀ (q : G ⧸ N) (m : M), m ∈ (B.parameterEnd A).range →
      (B.operators q : Module.End ℂ M) m ∈ (B.parameterEnd A).range := by
    rintro q m ⟨u, rfl⟩
    exact ⟨(B.operators q : Module.End ℂ M) u, B.parameterEnd_commutes A q u⟩
  obtain hzero | hsurj := hB.2 (B.parameterEnd A).range hstable
  · left
    have hS : B.parameterEnd A = 0 := LinearMap.range_eq_bot.mp hzero
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro t
    change A t = 0
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m e => simp [B.endomorphism_tmul A, hS]
    | add x y hx hy => simp [hx, hy]
  · right
    have hS : Function.Surjective (B.parameterEnd A) := LinearMap.range_eq_top.mp hsurj
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero A⟩
    | tmul m e =>
      obtain ⟨u, hu⟩ := hS m
      exact ⟨u ⊗ₜ[ℂ] e, by rw [B.endomorphism_tmul, hu]⟩
    | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by rw [map_add, hu, hv]⟩

/-- The ordinary tensor representation of an irreducible inverse-factor parameter
is irreducible; no tensor irreducibility or parametrisation premise is used. -/
theorem tensorRepresentation_irreducible (hB : IsProjectivelyIrreducible B.operators) :
    Representation.IsIrreducible B.tensorRepresentation := by
  letI : Nontrivial M := hB.1
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) ρ.asModule
  letI : Nontrivial E := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  have hpos : 0 < Module.finrank ℂ (M ⊗[ℂ] E) := by
    rw [Module.finrank_tensorProduct]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
  letI : Nontrivial (M ⊗[ℂ] E) := Module.finrank_pos_iff.mp hpos
  exact irreducible_of_endomorphisms_zero_or_surjective B.tensorRepresentation
    (B.endomorphism_zero_or_surjective hB)

end InverseParameter
end Feit.CliffordHom
