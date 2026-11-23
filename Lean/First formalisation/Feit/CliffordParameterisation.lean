import Feit.CliffordTensorIrreducibility
import Feit.CliffordEvaluation

/-!
# Actual two-sided projective Clifford recovery

The inverse parameter is the genuine normal-group Hom space. Evaluation
recovers each irreducible ordinary representation above the normal character.
The canonical pure-tensor map recovers an arbitrary parameter, and equivalence
of ordinary tensor representations is equivalent to equivalence of parameters.
No bijection or irreducibility conclusion is a structure field.
-/

noncomputable section
open scoped TensorProduct

namespace Feit.CliffordHom

section Recovery
variable {K G E W : Type*} [Field K] [Group G]
  [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N E}
  (P : Extension N ρ) (σ : Representation K G W)

/-- The actual inverse-factor parameter recovered from the ordinary module. -/
def Extension.recoveredParameter : InverseParameter P (Extension.Multiplicity (ρ := ρ) σ) where
  operators := P.quotientUnit σ
  mul := P.quotientUnit_mul σ

@[simp] theorem Extension.recoveredParameter_operators (q : G ⧸ N) :
    (P.recoveredParameter σ).operators q = P.quotientUnit σ q := rfl

end Recovery

section Equivalence
variable {K G E W Z : Type*} [Field K] [Group G]
  [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N E}
  (P : Extension N ρ) {σ : Representation K G W} {τ : Representation K G Z}

/-- An ordinary equivalence induces actual postcomposition on normal Hom spaces. -/
def multiplicityEquivOfEquiv (A : Representation.Equiv σ τ) :
    Extension.Multiplicity (ρ := ρ) σ ≃ₗ[K] Extension.Multiplicity (ρ := ρ) τ where
  toFun h :=
    { toLinearMap := A.toLinearMap.comp h.toLinearMap
      isIntertwining' n := by
        ext v
        change A (h (ρ n v)) = τ (n : G) (A (h v))
        rw [h.isIntertwining]
        exact Representation.IntertwiningMap.isIntertwining σ τ A.toIntertwiningMap _ _ }
  invFun h :=
    { toLinearMap := A.symm.toLinearMap.comp h.toLinearMap
      isIntertwining' n := by
        ext v
        change A.symm (h (ρ n v)) = σ (n : G) (A.symm (h v))
        rw [h.isIntertwining]
        exact Representation.IntertwiningMap.isIntertwining τ σ A.symm.toIntertwiningMap _ _ }
  left_inv h := by ext v; exact A.toLinearEquiv.symm_apply_apply (h v)
  right_inv h := by ext v; exact A.toLinearEquiv.apply_symm_apply (h v)
  map_add' h k := by ext v; exact map_add A (h v) (k v)
  map_smul' a h := by ext v; exact map_smul A a (h v)

@[simp] theorem multiplicityEquivOfEquiv_apply (A : Representation.Equiv σ τ)
    (h : Extension.Multiplicity (ρ := ρ) σ) (v : E) :
    multiplicityEquivOfEquiv (ρ := ρ) A h v = A (h v) := rfl

theorem multiplicityEquivOfEquiv_action (A : Representation.Equiv σ τ)
    (g : G) (h : Extension.Multiplicity (ρ := ρ) σ) :
    multiplicityEquivOfEquiv (ρ := ρ) A (P.action σ g h) =
      P.action τ g (multiplicityEquivOfEquiv (ρ := ρ) A h) := by
  ext v
  exact Representation.IntertwiningMap.isIntertwining σ τ A.toIntertwiningMap g _

theorem multiplicityEquivOfEquiv_quotientAction (A : Representation.Equiv σ τ)
    (q : G ⧸ N) (h : Extension.Multiplicity (ρ := ρ) σ) :
    multiplicityEquivOfEquiv (ρ := ρ) A (P.quotientAction σ q h) =
      P.quotientAction τ q (multiplicityEquivOfEquiv (ρ := ρ) A h) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  rw [P.quotientAction_mk, P.quotientAction_mk]
  exact multiplicityEquivOfEquiv_action P A g h
end Equivalence

namespace InverseParameter
section Equivalence
variable {K G E M L : Type*} [Field K] [Group G]
  [AddCommGroup E] [Module K E] [AddCommGroup M] [Module K M]
  [AddCommGroup L] [Module K L]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N E}
  {P : Extension N ρ} (B : InverseParameter P M) (C : InverseParameter P L)

/-- Equivalence means an actual linear equivalence intertwining each quotient operator. -/
def Equivalent : Prop := ∃ e : M ≃ₗ[K] L, ∀ q m,
  e ((B.operators q : Module.End K M) m) = (C.operators q : Module.End K L) (e m)

/-- Tensoring an actual parameter equivalence gives an ordinary equivalence. -/
def tensorEquiv (e : M ≃ₗ[K] L)
    (he : ∀ q m, e ((B.operators q : Module.End K M) m) =
      (C.operators q : Module.End K L) (e m)) :
    Representation.Equiv B.tensorRepresentation C.tensorRepresentation :=
  Representation.Equiv.mk (TensorProduct.congr e (LinearEquiv.refl K E)) (by
    intro g
    ext m v
    change e ((B.operators (QuotientGroup.mk' N g) : Module.End K M) m) ⊗ₜ[K]
      P.projective g v =
      (C.operators (QuotientGroup.mk' N g) : Module.End K L) (e m) ⊗ₜ[K]
        P.projective g v
    rw [he])
end Equivalence

section Complex
variable {G E M L : Type*} [Group G] [Finite G]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
  {N : Subgroup G} [N.Normal] {ρ : Representation ℂ N E}
  [Representation.IsIrreducible ρ]
  {P : Extension N ρ} (B : InverseParameter P M) (C : InverseParameter P L)

/-- Ordinary tensor equivalence reflects parameter equivalence by the canonical Hom recovery. -/
theorem equivalent_of_tensorEquiv
    (A : Representation.Equiv B.tensorRepresentation C.tensorRepresentation) :
    B.Equivalent C := by
  let e := B.multiplicityEquiv.trans
    ((multiplicityEquivOfEquiv (ρ := ρ) A).trans C.multiplicityEquiv.symm)
  refine ⟨e, ?_⟩
  intro q m
  apply C.multiplicityEquiv.injective
  change C.multiplicityEquiv
      (C.multiplicityEquiv.symm
        (multiplicityEquivOfEquiv (ρ := ρ) A
          (B.multiplicityEquiv ((B.operators q : Module.End ℂ M) m)))) = _
  rw [C.multiplicityEquiv.apply_symm_apply, ← B.multiplicityEquiv_quotientAction,
    multiplicityEquivOfEquiv_quotientAction]
  rw [← C.multiplicityEquiv_quotientAction]
  congr 1
  exact (C.multiplicityEquiv.apply_symm_apply _).symm

theorem equivalent_iff_tensorEquiv : B.Equivalent C ↔
    Nonempty (Representation.Equiv B.tensorRepresentation C.tensorRepresentation) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨B.tensorEquiv C e he⟩
  · rintro ⟨A⟩
    exact B.equivalent_of_tensorEquiv C A

/-- Equality of the actual ordinary traces detects exactly parameter equivalence. -/
theorem equivalent_iff_character_eq
    (hB : IsProjectivelyIrreducible B.operators)
    (hC : IsProjectivelyIrreducible C.operators) :
    B.Equivalent C ↔ B.tensorRepresentation.character = C.tensorRepresentation.character := by
  letI := B.tensorRepresentation_irreducible hB
  letI := C.tensorRepresentation_irreducible hC
  rw [B.equivalent_iff_tensorEquiv C,
    character_eq_iff_nonempty_representationEquiv]

/-- Every nonzero actual parameter gives a nonzero normal intertwiner into its tensor module. -/
theorem tensor_liesAbove [Nontrivial M] :
    ∃ f : Representation.IntertwiningMap ρ (B.tensorRepresentation.comp N.subtype), f ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  refine ⟨B.multiplicityEquiv m, ?_⟩
  intro h
  apply hm
  apply B.multiplicityEquiv.injective
  simpa using h

/-- Canonical recovery of an arbitrary parameter uses the literal map m ↦ (v ↦ m tensor v). -/
theorem equivalent_recovered : B.Equivalent (P.recoveredParameter B.tensorRepresentation) := by
  refine ⟨B.multiplicityEquiv, ?_⟩
  intro q m
  exact (B.multiplicityEquiv_quotientAction q m).symm
end Complex
end InverseParameter

namespace Extension
variable {G E W : Type*} [Group G] [Finite G]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {N : Subgroup G} [N.Normal] {ρ : Representation ℂ N E}
  [Representation.IsIrreducible ρ]
  (P : Extension N ρ) (σ : Representation ℂ G W)
  [Representation.IsIrreducible σ]
  (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0)

include hAbove in
theorem recoveredParameter_irreducible :
    IsProjectivelyIrreducible (P.recoveredParameter σ).operators :=
  P.quotientUnit_irreducible σ hAbove

theorem recovered_tensor_eq :
    (P.recoveredParameter σ).tensorRepresentation = P.tensorRepresentation σ hAbove := by
  ext g f v
  change (P.quotientAction σ (QuotientGroup.mk' N g) f) ⊗ₜ[ℂ] P.projective g v = _
  rw [P.quotientAction_mk]
  rfl

/-- The constructed inverse parameter tensors back to the original ordinary representation. -/
def recoveredEvaluationEquiv :
    Representation.Equiv (P.recoveredParameter σ).tensorRepresentation σ := by
  rw [P.recovered_tensor_eq σ hAbove]
  exact P.tensorEvaluationEquiv σ hAbove

include hAbove in
theorem recovered_character :
    (P.recoveredParameter σ).tensorRepresentation.character = σ.character :=
  Representation.char_iso (P.recoveredEvaluationEquiv σ hAbove)

end Extension
end Feit.CliffordHom
