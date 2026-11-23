import Feit.CliffordCharacterBijection

/-!
# Paired Clifford character bijections from a common projective factor

An actual quotient-group isomorphism transports each inverse-factor parameter
without changing its vector space. The resulting map of actual equivalence
classes is invertible and composes with the two proved Clifford parametrisations.
-/

noncomputable section

namespace Feit.CliffordHom

section QuotientTransport
variable {K G H E F M : Type*} [Field K] [Group G] [Group H]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
  [AddCommGroup M] [Module K M]
  {N : Subgroup G} [N.Normal] {L : Subgroup H} [L.Normal]
  {ρ : Representation K N E} {τ : Representation K L F}
  {P : Extension N ρ} {S : Extension L τ}
  (e : G ⧸ N ≃* H ⧸ L)
  (hf : ∀ q r, S.factor (e q) (e r) = P.factor q r)

include hf in
theorem paired_factor_reverse (q r : H ⧸ L) :
    P.factor (e.symm q) (e.symm r) = S.factor q r := by
  simpa using (hf (e.symm q) (e.symm r)).symm

/-- Pull the actual quotient operators across the quotient isomorphism. -/
def InverseParameter.across (B : InverseParameter P M) : InverseParameter S M where
  operators q := B.operators (e.symm q)
  mul q r := by
    rw [B.mul, e.symm.map_mul, paired_factor_reverse e hf]

@[simp] theorem InverseParameter.across_operators (B : InverseParameter P M) (q : H ⧸ L) :
    (B.across e hf).operators q = B.operators (e.symm q) := rfl

theorem InverseParameter.across_irreducible (B : InverseParameter P M)
    (hB : IsProjectivelyIrreducible B.operators) :
    IsProjectivelyIrreducible (B.across e hf).operators := by
  refine ⟨hB.1, ?_⟩
  intro T hT
  apply hB.2 T
  intro q m hm
  simpa using hT (e q) m hm

@[ext] theorem InverseParameter.ext_operators {B C : InverseParameter P M}
    (h : B.operators = C.operators) : B = C := by
  cases B
  cases C
  cases h
  rfl

theorem InverseParameter.across_inverse (B : InverseParameter P M) :
    (B.across e hf).across e.symm (paired_factor_reverse e hf) = B := by
  apply InverseParameter.ext_operators
  funext q
  simp

variable {M' : Type*} [AddCommGroup M'] [Module K M']

theorem InverseParameter.across_equivalent {B : InverseParameter P M}
    {C : InverseParameter P M'} (h : B.Equivalent C) :
    (B.across e hf).Equivalent (C.across e hf) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun q m => ha (e.symm q) m⟩

end QuotientTransport

section PairedCharacters
variable {G H E F : Type*} [Group G] [Finite G] [Group H] [Finite H]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  {N : Subgroup G} [N.Normal] {L : Subgroup H} [L.Normal]
  {ρ : Representation ℂ N E} [Representation.IsIrreducible ρ]
  {τ : Representation ℂ L F} [Representation.IsIrreducible τ]
  {P : Extension N ρ} {S : Extension L τ}
  (e : G ⧸ N ≃* H ⧸ L)
  (hf : ∀ q r, S.factor (e q) (e r) = P.factor q r)

/-- Quotient transport keeps the actual parameter dimension and vector space. -/
def ParameterRealization.across (B : ParameterRealization P) : ParameterRealization S where
  dimension := B.dimension
  parameter := B.parameter.across e hf
  irreducible := B.parameter.across_irreducible e hf B.irreducible

theorem ParameterRealization.across_inverse (B : ParameterRealization P) :
    (B.across e hf).across e.symm (paired_factor_reverse e hf) = B := by
  cases B with
  | mk d B hB =>
    change ParameterRealization.mk d _ _ = ParameterRealization.mk d B hB
    congr 1
    exact B.across_inverse e hf

/-- The induced map acts on actual projective equivalence classes. -/
def ProjectiveIrr.across : ProjectiveIrr P → ProjectiveIrr S :=
  Quotient.map (ParameterRealization.across e hf)
    (fun _ _ h => InverseParameter.across_equivalent e hf h)

@[simp] theorem ProjectiveIrr.across_mk (B : ParameterRealization P) :
    across e hf (Quotient.mk _ B) = Quotient.mk _ (B.across e hf) := rfl

/-- Transport across an actual quotient isomorphism is a proved parameter-class equivalence. -/
def ProjectiveIrr.acrossEquiv : ProjectiveIrr P ≃ ProjectiveIrr S where
  toFun := across e hf
  invFun := across e.symm (paired_factor_reverse e hf)
  left_inv x := by
    refine Quotient.inductionOn x ?_
    intro B
    simp only [across_mk, ParameterRealization.across_inverse]
    rfl
  right_inv x := by
    refine Quotient.inductionOn x ?_
    intro B
    change Quotient.mk _ (((B.across e.symm (paired_factor_reverse e hf)).across e hf)) =
      Quotient.mk _ B
    have h := B.across_inverse e.symm (paired_factor_reverse e hf)
    simpa using congrArg (Quotient.mk _) h

/-- The actual paired character bijection, constructed from the common factor. -/
def pairedCharacterEquiv :
    IrrAbove N.subtype (ParameterRealization.normalCharacter (ρ := ρ)) ≃
      IrrAbove L.subtype (ParameterRealization.normalCharacter (ρ := τ)) :=
  (ProjectiveIrr.characterEquiv (P := P)).symm.trans
    ((ProjectiveIrr.acrossEquiv e hf).trans (ProjectiveIrr.characterEquiv (P := S)))

/-- Every character pair is exactly the pair afforded by the same transported parameter. -/
theorem pairedCharacterEquiv_parameter (B : ParameterRealization P) :
    pairedCharacterEquiv e hf B.toIrrAbove = (B.across e hf).toIrrAbove := by
  change ProjectiveIrr.characterEquiv
    (ProjectiveIrr.acrossEquiv e hf (ProjectiveIrr.characterEquiv.symm B.toIrrAbove)) = _
  have h : ProjectiveIrr.characterEquiv.symm B.toIrrAbove = Quotient.mk _ B :=
    (ProjectiveIrr.characterEquiv (P := P)).symm_apply_apply (Quotient.mk _ B)
  rw [h]
  rfl

end PairedCharacters
end Feit.CliffordHom
