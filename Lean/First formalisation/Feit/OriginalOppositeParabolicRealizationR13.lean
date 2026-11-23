import Feit.OriginalParabolicCoefficientMatrixReturnR13
import Feit.OriginalParabolicCoefficientCharacterR13
import Feit.CorrectedProjectiveRealizationR2
import Feit.OriginalParabolicIntersectionR13

/-! The literal original opposite-parabolic data yield an actual matched-pair
realization for the original irreducible induced character and action image.
Only the existing Brauer input for the one constructed lower finite cover
is supplied. The two-label action, upper irreducibility, common factor,
centralizer scalar and simultaneous field returns are all derived. -/
noncomputable section
open scoped Classical
namespace Feit.OriginalOppositeParabolicRealizationR13
open ParabolicLeviProjectionR13 OriginalParabolicCoefficientModelR13
  OriginalParabolicCoefficientGlobalR13 OriginalParabolicCoefficientMatricesR13
  ProjectiveMatrixDuality

variable {A : Type} [Group A] [Fintype A]
  (N H : Subgroup A) [N.Normal] (θ : Irr (N.subgroupOf H))

local instance subgroupFintype (S : Subgroup A) : Fintype S := Fintype.ofFinite _
local instance realizationIrreducible :
    Representation.IsIrreducible θ.realization.representation := θ.realization.irreducible
local instance realizationNonempty : Nonempty (Fin θ.realization.dimension) :=
  ⟨⟨0, θ.realization.degree_pos⟩⟩

theorem realization_invariant
    (hinv : ∀ h : H, ∀ l : N.subgroupOf H,
      θ (conjugationAction (N.subgroupOf H) h l) = θ l)
    (h : H) (l : N.subgroupOf H) :
    θ.realization.representation.character (conjugationAction (N.subgroupOf H) h l) =
      θ.realization.representation.character l := by
  change θ.realization.character _ = θ.realization.character _
  rw [θ.realization_character]
  exact hinv h l

variable
  (hinv : ∀ h : H, ∀ l : N.subgroupOf H,
    θ (conjugationAction (N.subgroupOf H) h l) = θ l)
  (hB : BrauerRealisationInput (InvariantLowerFiniteCoverR13.Cover
    (N.subgroupOf H) θ.realization.representation (realization_invariant N H θ hinv)))
  (hNH : N ⊔ H = ⊤) (hC : Subgroup.centralizer (N : Set A) ≤ H)
  (P Q U W : Subgroup N)
  (hPproper : P < ⊤) (hQproper : Q < ⊤)
  (hLP : H.subgroupOf N ≤ P) (hLQ : H.subgroupOf N ≤ Q)
  (hUP : U ≤ P) (hWQ : W ≤ Q)
  (hLU : (H.subgroupOf N) ⊓ U = ⊥) (hLW : (H.subgroupOf N) ⊓ W = ⊥)
  (hfactorP : ∀ p : P, ∃ l : H.subgroupOf N, ∃ u : U, (p : N) = l * u)
  (hfactorQ : ∀ p : Q, ∃ l : H.subgroupOf N, ∃ w : W, (p : N) = l * w)
  [hUN : (U.subgroupOf P).Normal] [hWN : (W.subgroupOf Q).Normal]
  (hUQ : U ⊓ Q = ⊥) (hWP : W ⊓ P = ⊥)
  (k : ℕ) (hk : 0 < k) (hUcard : Nat.card U = k ^ 2) (hWcard : Nat.card W = k ^ 2)
  (hp : ∀ h : H,
    (P.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = P ∧
      U.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = U ∧
      Q.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = Q ∧
      W.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = W) ∨
    (P.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = Q ∧
      U.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = W ∧
      Q.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = P ∧
      W.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = U))
  (χ : Irr N)
  (hχ : (χ : N → ℂ) = inducedCharacterFunction P
    (fun p => θ (OrdinaryInductionPacketTotalR6.intersectionEquiv H N
      (projection P (H.subgroupOf N) U hLP hUP hLU hfactorP p))))

include hinv hB hNH hC hPproper hQproper hLP hLQ hUP hWQ hLU hLW
  hfactorP hfactorQ hUN hWN hUQ hWP hk hUcard hWcard hp hχ in
theorem exists_realization_with_original_intersection :
    ∃ D : CyclotomicMatchedPairRealization N χ.realization (conjugationImage N),
      ∃ f : (N ⊓ H : Subgroup A) ≃* (D.normal ⊓ D.lower : Subgroup D.ambient),
        (∀ m, D.normalEquiv ⟨(f m).val, (f m).property.1⟩ = ⟨m.val, m.property.1⟩) ∧
        (∀ m, D.pair.alpha.character (f m) =
          θ ((CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N H).symm m)) := by
  let τ := θ.realization.representation
  let ht := realization_invariant N H θ hinv
  have hτ : τ.character = (θ : N.subgroupOf H → ℂ) := θ.realization_character
  have hχτ : (χ : N → ℂ) = inducedCharacterFunction P
      (fun p => τ.character (OrdinaryInductionPacketTotalR6.intersectionEquiv H N
        (projection P (H.subgroupOf N) U hLP hUP hLU hfactorP p))) := by
    rw [hτ]
    exact hχ
  let RP := inflate P (H.subgroupOf N) U hLP hUP hLU hfactorP
    (leviRepresentation H N τ ht hB)
  letI : Representation.IsIrreducible (Representation.coind P.subtype
      (coordinateScalarExtension (algebraMap cyclotomicClosure ℂ) RP)) :=
    OriginalParabolicCoefficientCharacterR13.mapped_coind_irreducible
      H N τ ht hB P U hLP hUP hLU hfactorP χ hχτ
  obtain ⟨s, hsP, hsU, hsL, hsC⟩ :=
    OriginalParabolicPairActionR13.exists_pair_action N H P Q U W hLP hUP hp
  have hM : N ⊓ H < N :=
    OriginalParabolicIntersectionR13.intersection_lt_of_le_proper N H P hLP hPproper
  let X := upperMatrix N H τ ht hB P Q U W hLP hLQ hUP hWQ hLU hLW
    hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hsP hsU
  let Y := InvariantLowerCyclotomicModelR13.projective (N.subgroupOf H) τ ht hB
  let α := quotientCocycle N H τ ht hNH
  let ι := InvariantLowerCyclotomicModelR13.coefficientInclusion (N.subgroupOf H) τ ht
  let e := CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N H
  let β := θ.realization.pullbackOfEquiv e.symm
  let z := InvariantLowerCoefficientScalarR13.centralizerScalar N H τ ht hB hC
  have hX1 : X 1 = 1 := upperMatrix_one N H τ ht hB P Q U W hLP hLQ hUP hWQ
    hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hsP hsU
  have hY1 : Y 1 = 1 := InvariantLowerCyclotomicModelR13.projective_one
    (N.subgroupOf H) τ ht hB
  have hXmul (a b : A) : X a * X b = scalar
      (ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * X (a * b) :=
    upperMatrix_mul N H τ ht hB P Q U W hLP hLQ hUP hWQ hLU hLW
      hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hsP hsU hsL a b
  have hYmul (a b : H) : Y a * Y b = scalar
      (ι (α (QuotientGroup.mk' N (a : A)) (QuotientGroup.mk' N (b : A)))) * Y (a * b) :=
    lowerMatrix_mul N H τ ht hB hNH a b
  have hXχ (n : N) : ((Matrix.trace (X (n : A)).val : cyclotomicClosure) : ℂ) =
      χ.realization.character n :=
    (upperMatrix_affords N H τ ht hB P Q U W hLP hLQ hUP hWQ hLU hLW
      hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hsP hsU χ hχτ n).trans
        (congrFun χ.realization_character n).symm
  have htrace {j : ℕ} {G : Type} [Group G]
      (R : Representation cyclotomicClosure G (Fin j → cyclotomicClosure)) (g : G) :
      Matrix.trace (representationMatrixOver R g).val = R.character g :=
    (LinearMap.trace_eq_matrix_trace cyclotomicClosure (Pi.basisFun _ _) (R g)).symm
  have hYβ (m : (N ⊓ H : Subgroup A)) :
      ((Matrix.trace (Y ⟨m.val, m.property.2⟩).val : cyclotomicClosure) : ℂ) =
        β.character m := by
    let l : N.subgroupOf H := ⟨⟨m.val, m.property.2⟩, m.property.1⟩
    change ((Matrix.trace (InvariantLowerCyclotomicModelR13.projective
      (N.subgroupOf H) τ ht hB l.val).val : cyclotomicClosure) : ℂ) = β.character m
    rw [InvariantLowerCyclotomicModelR13.projective_normal, htrace]
    exact InvariantLowerCyclotomicModelR13.normal_character (N.subgroupOf H) τ ht hB l
  have hXz (c : Subgroup.centralizer (N : Set A)) : X c.val = scalar (z c) := by
    apply upperMatrix_centralizer_scalar N H τ ht hB P Q U W hLP hLQ hUP hWQ hLU hLW
      hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hsP hsU hsL hC c
    exact congrArg (fun p : Equiv.Perm Bool => p false)
      (hsC ⟨(c : A), hC c.property⟩ c.property)
  have hYz (c : Subgroup.centralizer (N : Set A)) :
      Y ⟨c.val, hC c.property⟩ = scalar (z c) :=
    InvariantLowerCoefficientScalarR13.centralizerScalar_projective N H τ ht hB hC c
  have hβfield : β.field = θ.field :=
    (θ.realization.pullback_field e.symm.toMonoidHom e.symm.surjective).trans
      θ.realization_field
  have hτfield : characterField τ.character ≤ β.field := by
    simpa only [hτ, hβfield, Irr.field] using (le_refl θ.field)
  have hret (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hσ : FixesFieldInCyclotomicClosure β.field σ) :
      ∃ (v : A ⧸ N → cyclotomicClosureˣ)
        (S : (Matrix (Fin (Module.finrank cyclotomicClosure
          (Representation.coindV P.subtype RP)))
          (Fin (Module.finrank cyclotomicClosure (Representation.coindV P.subtype RP)))
          cyclotomicClosure)ˣ)
        (T : (Matrix (Fin (Module.finrank ℂ (Fin θ.realization.dimension → ℂ)))
          (Fin (Module.finrank ℂ (Fin θ.realization.dimension → ℂ))) cyclotomicClosure)ˣ),
        (∀ a, S * coefficient σ.toRingEquiv (X a) =
          scalar (v (QuotientGroup.mk' N a)) * X a * S) ∧
        (∀ h : H, T * coefficient σ.toRingEquiv (Y h) =
          scalar (v (QuotientGroup.mk' N (h : A))) * Y h * T) := by
    have hm :=
      OriginalParabolicCoefficientMatrixReturnR13.exists_original_return
        N H τ ht hB P Q U W hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ
        hWP k hk hUcard hWcard hNH s hsP hsU β.field hτfield σ hσ
    obtain ⟨v, S, T, _, hu, hl⟩ := hm
    exact ⟨v, S, T, hu, hl⟩
  obtain ⟨D, f, hn, hβ⟩ :=
    CorrectedProjectiveMatchedPairR2.exists_realization_with_original_intersection
      N α ι H X Y hX1 hY1 hXmul hYmul hNH hC hM χ.realization β hXχ hYβ z hXz hYz hret
  refine ⟨D, f, hn, ?_⟩
  intro m
  exact (hβ m).trans (congrFun θ.realization_character (e.symm m))

end Feit.OriginalOppositeParabolicRealizationR13
