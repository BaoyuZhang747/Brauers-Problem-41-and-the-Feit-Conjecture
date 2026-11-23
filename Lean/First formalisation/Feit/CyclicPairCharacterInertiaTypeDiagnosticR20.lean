import Feit.MatrixComponentInertiaConverseR20
import Feit.CyclicPairProjectorStabilizerR20
import Feit.NormalRepresentationInertia
import Mathlib.Tactic.Trace

/-! The SAME occurring ordinary constituent has literal inertia equal to the
square subgroup when its actual tensor-component labels are unequal. Ambient
covariance is derived from the original extension and restriction; the
character-to-block equivalence uses its given chosen range, without reselection. -/

noncomputable section
open scoped TensorProduct
namespace Feit.CyclicPairCharacterInertiaR20
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open SourceHeckeCornerR2 RationalHeckeCornerR2 MatrixComponentRangeR14
open StandardMatrixProductCornerR2 RepresentationIdempotentCornerR2

variable {G : Type*} [Group G] (φ : MulAut G)

/-- Actual ambient conjugation in the original group coordinates. -/
theorem inl_conjugation (a : Ambient φ) (g : G) :
    a * SemidirectProduct.inl g * a⁻¹ =
      SemidirectProduct.inl (a.left * (a.right : MulAut G) g * a.left⁻¹) := by
  calc
    a * SemidirectProduct.inl g * a⁻¹ =
        (SemidirectProduct.inl a.left * SemidirectProduct.inr a.right) *
          SemidirectProduct.inl g *
          (SemidirectProduct.inl a.left * SemidirectProduct.inr a.right)⁻¹ := by
      rw [SemidirectProduct.inl_left_mul_inr_right]
    _ = SemidirectProduct.inl a.left *
        (SemidirectProduct.inr a.right * SemidirectProduct.inl g *
          SemidirectProduct.inr a.right⁻¹) *
        SemidirectProduct.inl a.left⁻¹ := by
      simp only [mul_inv_rev, map_inv, mul_assoc]
    _ = SemidirectProduct.inl
        (a.left * (a.right : MulAut G) g * a.left⁻¹) := by
      rw [← SemidirectProduct.inl_aut]
      simp only [map_mul, map_inv]
      rfl

theorem normal_conjugation_coordinates (a : Ambient φ) (g : G) :
    (normalEquiv φ).symm (MulAut.conjNormal a (normalEquiv φ g)) =
      a.left * (a.right : MulAut G) g * a.left⁻¹ := by
  have h := congrArg (fun x : normal φ => (x : Ambient φ))
    ((normalEquiv φ).apply_symm_apply (MulAut.conjNormal a (normalEquiv φ g)))
  change SemidirectProduct.inl
    ((normalEquiv φ).symm (MulAut.conjNormal a (normalEquiv φ g))) =
      a * SemidirectProduct.inl g * a⁻¹ at h
  exact congrArg SemidirectProduct.left (h.trans (inl_conjugation φ a g))

variable [Fintype G] (η : Irr G)

/-- The existing representation-inertia subgroup is the original character's
literal conjugation inertia in the same normal-group coordinates. -/
theorem normal_inertia_iff_character (a : Ambient φ) :
    a ∈ NormalRepresentationInertia.inertia (normal φ)
      (η.realization.representation.comp (normalEquiv φ).symm.toMonoidHom) ↔
      ∀ g, η (a.left * (a.right : MulAut G) g * a.left⁻¹) = η g := by
  let τ := η.realization.representation.comp (normalEquiv φ).symm.toMonoidHom
  let σ := NormalRepresentationInertia.conjugate (normal φ) τ a
  letI : IsIrreducible η.realization.representation := η.realization.irreducible
  letI : IsIrreducible τ :=
    (isIrreducible_comp_iff_of_surjective η.realization.representation
      (normalEquiv φ).symm.toMonoidHom (normalEquiv φ).symm.surjective).mpr inferInstance
  letI : IsIrreducible σ :=
    (isIrreducible_comp_iff_of_surjective τ
      (MulAut.conjNormal a).toMonoidHom (MulAut.conjNormal a).surjective).mpr inferInstance
  change Nonempty (Representation.Equiv τ σ) ↔ _
  rw [← character_eq_iff_nonempty_representationEquiv τ σ]
  have hχ : η.realization.representation.character = (η : G → ℂ) :=
    η.realization_character
  constructor
  · intro h g
    have h' := congrFun h (normalEquiv φ g)
    change η.realization.representation.character g =
      η.realization.representation.character
        ((normalEquiv φ).symm (MulAut.conjNormal a (normalEquiv φ g))) at h'
    rw [normal_conjugation_coordinates, hχ] at h'
    exact h'.symm
  · intro h
    funext x
    obtain ⟨g, rfl⟩ := (normalEquiv φ).surjective x
    change η.realization.representation.character g =
      η.realization.representation.character
        ((normalEquiv φ).symm (MulAut.conjNormal a (normalEquiv φ g)))
    rw [normal_conjugation_coordinates, hχ]
    exact (h g).symm

variable {H ι V : Type*} [Ring H] [Algebra ℚ H]
  [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : H ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)
  [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
  (α : ℂ ⊗[ℚ] (H ⊗[ℚ] H) ≃ₐ[ℂ] IntertwiningMap ρ ρ)
  (htwo : 2 ∣ orderOf φ) (E : Representation ℂ (Ambient φ) V)
  (hrest : ∀ g, E (SemidirectProduct.inl g) = ρ g) (R : Hˣ)
  (hact : ∀ x y : H,
    (E.asGroupHom (generatorElement φ)).val *
        (image ρ α (x ⊗ₜ[ℚ] y)).toLinearMap *
        (E.asGroupHom (generatorElement φ)).inv =
      (image ρ α (y ⊗ₜ[ℚ] (R.val * x * R.inv))).toLinearMap)

local notation "pn" => (fun p : ι × ι => n (Prod.fst p) × n (Prod.snd p))
local notation "ET" => SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
local notation "Φ" => matrixDecomposition pn (ET) ρ α

variable (j₀ : ∀ p : ι × ι, pn p)
  (f : IntertwiningMap η.realization.representation ρ) (hf : f ≠ 0)
  (i j : ι) (xi : n i) (xj : n j) (hne : i ≠ j)
  (hη : Nonempty (Representation.Equiv η.realization.representation
    (rangeRepresentation ρ (MatrixProductRangeIrreducibilityR2.imageIdempotent pn ρ (Φ) (i, j) (j₀ (i, j))))))

include n eA ρ α j₀ hf hη in
private theorem tensor_component_commutes_iff
    (b : MulAut G) (T : (Module.End ℂ V)ˣ)
    (hT : ∀ g, T.val * ρ g * T.inv = ρ (b g)) :
    Commute T.val (component pn ρ (Φ) (i, j) 1).toLinearMap ↔
      ∀ g, η (b g) = η g := by
  generalize hΦ :
    (Φ : MatrixProduct (K := ℂ) pn ≃ₐ[ℂ] IntertwiningMap ρ ρ) = Ψ at hη ⊢
  run_tac
    Lean.Elab.Tactic.withMainContext do
      let emitBounded (label : String) (ty : Lean.Expr) : Lean.Elab.Tactic.TacticM Unit := do
        let rendered ← Lean.withOptions
            (fun opts => (opts.setBool `pp.explicit true).setBool `pp.universes true
              |>.setBool `pp.instances true |>.setBool `pp.proofs false
              |>.setBool `pp.deepTerms false |>.set `pp.deepTerms.threshold (18 : Nat)) do
          pure (← Lean.Meta.ppExpr ty).pretty
        let bounded := String.ofList (rendered.toList.take 8000)
        Lean.logInfo (label ++ "\n" ++ bounded ++
          (if rendered.length > 8000 then "\n[TRUNCATED_AT_8000_CHARACTERS]" else ""))
      let actual := (← Lean.Meta.getLocalDeclFromUserName `hη).type
      emitBounded "PAIR_HETA_ACTUAL_AFTER_GENERALIZE" actual
      let partialTerm ← Lean.Elab.Tactic.elabTerm
        (← `(MatrixComponentInertiaConverseR20.unit_component_commutes_iff
          ρ η pn Ψ j₀ f hf (i, j))) none
      let partialType ← Lean.Meta.whnf (← Lean.Meta.inferType partialTerm)
      let .forallE _ expected _ _ := partialType
        | Lean.throwError "PAIR_HETA_EXPECTED_ARGUMENT_NOT_FORALL"
      emitBounded "PAIR_HETA_PARENT_EXPECTED_ARGUMENT" expected
  exact MatrixComponentInertiaConverseR20.unit_component_commutes_iff
    ρ η pn Ψ j₀ f hf (i, j) hη b T hT

include n eA ρ α j₀ hrest hact htwo hf hne hη xi xj in
/-- The original constituent is invariant under precisely the literal square
subgroup; this is derived from its SAME full-block label and ambient action. -/
theorem character_fixed_iff_square (a : Ambient φ) :
    (∀ g, η (a.left * (a.right : MulAut G) g * a.left⁻¹) = η g) ↔
      a ∈ CyclicSquareAmbientR19.squareSubgroup φ := by
  let b : MulAut G := MulAut.conj a.left * (a.right : MulAut G)
  have hcov : ∀ g, (E.asGroupHom a).val * ρ g * (E.asGroupHom a).inv =
      ρ (b g) := by
    intro g
    change E a * ρ g * E a⁻¹ = ρ (b g)
    calc
      E a * ρ g * E a⁻¹ = E (a * SemidirectProduct.inl g * a⁻¹) := by
        rw [map_mul, map_mul, hrest]
      _ = E (SemidirectProduct.inl
          (a.left * (a.right : MulAut G) g * a.left⁻¹)) :=
        congrArg E (inl_conjugation φ a g)
      _ = ρ (b g) := hrest _
  have hiff := tensor_component_commutes_iff
    η n eA ρ α j₀ f hf i j hη b (E.asGroupHom a) hcov
  have hs := CyclicPairProjectorStabilizerR20.commute_iff_square
    n eA ρ α φ htwo E hrest R hact i j xi xj hne a
  exact hiff.symm.trans hs

include n eA ρ α j₀ hrest hact htwo hf hne hη xi xj in
/-- Equality with the existing literal normal-representation inertia subgroup,
not merely the stabilizer of independently supplied labels. -/
theorem inertia_eq_square :
    NormalRepresentationInertia.inertia (normal φ)
      (η.realization.representation.comp (normalEquiv φ).symm.toMonoidHom) =
      CyclicSquareAmbientR19.squareSubgroup φ := by
  ext a
  exact (normal_inertia_iff_character φ η a).trans
    (character_fixed_iff_square φ η n eA ρ α htwo E hrest R hact
      j₀ f hf i j xi xj hne hη a)

end Feit.CyclicPairCharacterInertiaR20
