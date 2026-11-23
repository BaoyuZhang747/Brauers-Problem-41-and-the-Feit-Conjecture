import Feit.CliffordParameterisation
import Feit.ClosureCliffordEvaluation

/-!
# Coordinates on the genuine Clifford multiplicity space

The inverse-factor matrices are obtained by choosing a basis of the actual
normal-group intertwining space. Literal evaluation recovers the original
coefficient representation under the proved complex Clifford hypotheses.
No parameter, factor law, or evaluation equivalence is supplied as an input.
-/

noncomputable section
open scoped TensorProduct

namespace Feit.CliffordHom

/-- Literal projective irreducibility is invariant under an actual intertwining
linear equivalence. -/
theorem projectivelyIrreducible_of_equiv
    {K Q M L : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup L] [Module K L]
    {B : Q → (Module.End K M)ˣ} {C : Q → (Module.End K L)ˣ}
    (e : M ≃ₗ[K] L)
    (he : ∀ q x, e ((B q : Module.End K M) x) = (C q : Module.End K L) (e x))
    (hC : IsProjectivelyIrreducible C) : IsProjectivelyIrreducible B := by
  letI : Nontrivial L := hC.1
  refine ⟨e.symm.injective.nontrivial, ?_⟩
  intro T hT
  have hs : ∀ q y, y ∈ T.map e.toLinearMap →
      (C q : Module.End K L) y ∈ T.map e.toLinearMap := by
    intro q y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨(B q : Module.End K M) x, hT q x hx, he q x⟩
  rcases hC.2 (T.map e.toLinearMap) hs with h | h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

namespace InverseParameter
variable {K G E M L : Type*} [Field K] [Group G]
  [AddCommGroup E] [Module K E] [AddCommGroup M] [Module K M]
  [AddCommGroup L] [Module K L]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N E}
  {P : Extension N ρ} (B : InverseParameter P M)

/-- Change the actual parameter coordinates by conjugation. -/
def multiplicityTransport (e : M ≃ₗ[K] L) : InverseParameter P L where
  operators q := Units.map (e.conjAlgEquiv K).toMonoidHom (B.operators q)
  mul q r := by
    change e.conjAlgEquiv K _ * e.conjAlgEquiv K _ = _
    rw [← map_mul, B.mul, map_smul]
    rfl

@[simp] theorem multiplicityTransport_apply (e : M ≃ₗ[K] L) (q : G ⧸ N) (x : L) :
    ((B.multiplicityTransport e).operators q : Module.End K L) x =
      e ((B.operators q : Module.End K M) (e.symm x)) := rfl

/-- The changed parameter has the same ordinary tensor module. -/
def multiplicityTransportTensorEquiv (e : M ≃ₗ[K] L) :
    Representation.Equiv (B.multiplicityTransport e).tensorRepresentation B.tensorRepresentation :=
  (B.multiplicityTransport e).tensorEquiv B e.symm (by intro q x; simp)

end InverseParameter

namespace Extension
variable {K G E W : Type*} [Field K] [Group G]
  [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N E}
  (P : Extension N ρ) (σ : Representation K G W)
  [FiniteDimensional K E] [FiniteDimensional K W]

/-- The dimension is that of the actual normal-group Hom space. -/
abbrev multiplicityDimension : ℕ := Module.finrank K (Multiplicity (ρ := ρ) σ)

/-- Coordinates in a chosen finite basis of the actual multiplicity space. -/
def multiplicityCoordinates : Multiplicity (ρ := ρ) σ ≃ₗ[K]
    (Fin (multiplicityDimension (ρ := ρ) σ) → K) :=
  (Module.finBasis K (Multiplicity (ρ := ρ) σ)).equivFun

/-- An actual inverse-factor parameter on the finite coordinate space. -/
def coordinateParameter : InverseParameter P
    (Fin (multiplicityDimension (ρ := ρ) σ) → K) :=
  (P.recoveredParameter σ).multiplicityTransport (multiplicityCoordinates σ)

/-- Its matrices are units, obtained from the endomorphism algebra isomorphism. -/
def coordinateMatrices (q : G ⧸ N) :
    (Matrix (Fin (multiplicityDimension (ρ := ρ) σ))
      (Fin (multiplicityDimension (ρ := ρ) σ)) K)ˣ :=
  Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom
    ((P.coordinateParameter σ).operators q)

@[simp] theorem coordinateMatrices_toLin (q : G ⧸ N) :
    Matrix.toLin' (P.coordinateMatrices σ q : Matrix (Fin (multiplicityDimension (ρ := ρ) σ)) (Fin (multiplicityDimension (ρ := ρ) σ)) K) =
      ((P.coordinateParameter σ).operators q : Module.End K (Fin (multiplicityDimension (ρ := ρ) σ) → K)) := by
  exact LinearMap.toMatrix'.symm_apply_apply _

/-- The inverse factor law is proved from the Clifford Hom action. -/
theorem coordinateMatrices_hasMatrixFactor :
    ProjectiveCochains.HasMatrixFactor (fun q r => (P.factor q r)⁻¹)
      (fun q => (P.coordinateMatrices σ q : Matrix (Fin (multiplicityDimension (ρ := ρ) σ)) (Fin (multiplicityDimension (ρ := ρ) σ)) K)) := by
  intro q r
  change LinearMap.toMatrixAlgEquiv' _ * LinearMap.toMatrixAlgEquiv' _ = _
  rw [← map_mul, (P.coordinateParameter σ).mul, map_smul]
  simp [coordinateMatrices]

@[simp] theorem coordinateParameter_apply (q : G ⧸ N)
    (x : Fin (multiplicityDimension (ρ := ρ) σ) → K) :
    ((P.coordinateParameter σ).operators q : Module.End K (Fin (multiplicityDimension (ρ := ρ) σ) → K)) x =
      multiplicityCoordinates σ
        (P.quotientAction σ q ((multiplicityCoordinates σ).symm x)) := rfl

end Extension

section Evaluation
variable {K G m n : Type*} [Field K] [Group G] [Finite G]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N (m → K)}
  (φ : K →+* ℂ) (P : Extension N ρ) (W : Representation K G (n → K))
  [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
  [Representation.IsIrreducible (coordinateScalarExtension φ W)]
  (hAbove : ∃ f : Representation.IntertwiningMap (coordinateScalarExtension φ ρ)
    ((coordinateScalarExtension φ W).comp N.subtype), f ≠ 0)

/-- The actual recovered parameter tensor is equivalent to the original module
over its given coefficient field, by literal evaluation. -/
def Extension.coefficientRecoveredEvaluationEquiv :
    Representation.Equiv (P.recoveredParameter W).tensorRepresentation W :=
  Representation.Equiv.mk (coefficientCliffordEvaluationEquiv φ P W hAbove) (by
    intro g
    apply TensorProduct.ext'
    intro f x
    change (P.quotientAction W (QuotientGroup.mk' N g) f) (P.projective g x) = W g (f x)
    rw [P.quotientAction_mk]
    exact P.evaluation_equivariant W g f x)

/-- Coordinates on the actual Hom space recover the prescribed coefficient
representation. Evaluation bijectivity is a conclusion of Clifford theory. -/
def Extension.coordinateEvaluationEquiv :
    Representation.Equiv (P.coordinateParameter W).tensorRepresentation W :=
  ((P.recoveredParameter W).multiplicityTransportTensorEquiv (Extension.multiplicityCoordinates W)).trans
    (P.coefficientRecoveredEvaluationEquiv φ W hAbove)

@[simp] theorem Extension.coordinateEvaluationEquiv_tmul
    (a : Fin (Extension.multiplicityDimension (ρ := ρ) W) → K) (v : m → K) :
    P.coordinateEvaluationEquiv φ W hAbove (a ⊗ₜ[K] v) =
      (Extension.multiplicityCoordinates W).symm a v := rfl

end Evaluation
end Feit.CliffordHom
