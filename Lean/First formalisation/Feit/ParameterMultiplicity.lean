import Feit.CanonicalMultiplicity
import Feit.CliffordTensor

/-!
# Recovery of an actual inverse-factor parameter

The canonical pure-tensor map identifies an arbitrary projective parameter
with the genuine normal-group Hom space of its ordinary tensor module. The
constructed Clifford action corresponds to the original parameter operators.
-/

noncomputable section
open scoped TensorProduct

namespace Feit.CliffordHom.InverseParameter

variable {G V M : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  {N : Subgroup G} [N.Normal] {ρ : Representation ℂ N V}
  {P : Extension N ρ} (B : InverseParameter P M)

/-- The pure-tensor intertwiner into the actual normal restriction. -/
def multiplicityIntertwiner (u : M) : Representation.IntertwiningMap ρ
    (B.tensorRepresentation.comp N.subtype) where
  toLinearMap := TensorProduct.mk ℂ M V u
  isIntertwining' n := by
    change (TensorProduct.mk ℂ M V u).comp (ρ n) =
      ((B.tensorRepresentation.comp N.subtype) n).comp (TensorProduct.mk ℂ M V u)
    rw [B.normal_restriction]
    exact (canonicalMultiplicityIntertwiner ρ u).isIntertwining' n

@[simp]
theorem multiplicityIntertwiner_apply (u : M) (v : V) :
    B.multiplicityIntertwiner u v = TensorProduct.tmul ℂ u v := rfl

/-- The actual parameter-to-Hom linear map. -/
def multiplicityMap : M →ₗ[ℂ] Representation.IntertwiningMap ρ
    (B.tensorRepresentation.comp N.subtype) where
  toFun := B.multiplicityIntertwiner
  map_add' u w := by ext v; simp [TensorProduct.add_tmul]
  map_smul' a u := by ext v; simp [TensorProduct.smul_tmul']

@[simp]
theorem multiplicityMap_apply (u : M) (v : V) :
    B.multiplicityMap u v = TensorProduct.tmul ℂ u v := rfl

theorem multiplicityMap_injective [Representation.IsIrreducible ρ] :
    Function.Injective B.multiplicityMap := by
  intro u w h
  apply canonicalMultiplicityMap_injective ρ
  ext v
  exact congrArg (fun f => f v) h

theorem multiplicityMap_bijective [Representation.IsIrreducible ρ] :
    Function.Bijective B.multiplicityMap := by
  have hdim : Module.finrank ℂ (Representation.IntertwiningMap ρ
      (B.tensorRepresentation.comp N.subtype)) = Module.finrank ℂ M := by
    rw [B.normal_restriction]
    exact finrank_canonicalMultiplicity ρ
  exact ⟨B.multiplicityMap_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mp
      B.multiplicityMap_injective⟩

/-- The canonical equivalence with the Hom space of the actual ordinary
tensor representation. -/
def multiplicityEquiv [Representation.IsIrreducible ρ] :
    M ≃ₗ[ℂ] Representation.IntertwiningMap ρ (B.tensorRepresentation.comp N.subtype) :=
  LinearEquiv.ofBijective B.multiplicityMap B.multiplicityMap_bijective

@[simp]
theorem multiplicityEquiv_apply [Representation.IsIrreducible ρ] (u : M) (v : V) :
    B.multiplicityEquiv u v = TensorProduct.tmul ℂ u v := rfl

/-- The full-group Clifford action on the canonical Hom space recovers the
given quotient parameter action exactly. -/
theorem multiplicityMap_action (g : G) (u : M) :
    P.action B.tensorRepresentation g (B.multiplicityMap u) =
      B.multiplicityMap ((B.operators (QuotientGroup.mk' N g) : Module.End ℂ M) u) := by
  ext v
  simp [Extension.action_apply]

/-- The same exact compatibility on the genuine quotient. -/
theorem multiplicityMap_quotientAction (q : G ⧸ N) (u : M) :
    P.quotientAction B.tensorRepresentation q (B.multiplicityMap u) =
      B.multiplicityMap ((B.operators q : Module.End ℂ M) u) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    change P.quotientAction B.tensorRepresentation (QuotientGroup.mk' N g)
      (B.multiplicityMap u) =
      B.multiplicityMap ((B.operators (QuotientGroup.mk' N g) : Module.End ℂ M) u)
    rw [P.quotientAction_mk]
    exact B.multiplicityMap_action g u

theorem multiplicityEquiv_quotientAction [Representation.IsIrreducible ρ]
    (q : G ⧸ N) (u : M) :
    P.quotientAction B.tensorRepresentation q (B.multiplicityEquiv u) =
      B.multiplicityEquiv ((B.operators q : Module.End ℂ M) u) :=
  B.multiplicityMap_quotientAction q u

end Feit.CliffordHom.InverseParameter
