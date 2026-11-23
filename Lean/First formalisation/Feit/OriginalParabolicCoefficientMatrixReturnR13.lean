import Feit.OriginalParabolicCoefficientMatricesR13
import Feit.OriginalParabolicCoefficientGlobalReturnR13

/-! The original field condition yields one quotient cochain and simultaneous
return matrices for the actual global upper and the SAME lower model. -/
noncomputable section
open scoped Classical
namespace Feit.OriginalParabolicCoefficientMatrixReturnR13
open ParabolicLeviProjectionR13 OriginalParabolicCoefficientModelR13
  OriginalParabolicCoefficientGlobalR13 SemilinearBasisMatrixReturnR13
  CoefficientBasisScalarR13 ProjectiveMatrixDuality CoinducedSemilinearReturnR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {A V : Type} [Group A] [Fintype A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (N H : Subgroup A) [N.Normal]
  (τ : Representation ℂ (N.subgroupOf H) V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : N.subgroupOf H,
    τ.character (conjugationAction (N.subgroupOf H) h l) = τ.character l)
  (hB : BrauerRealisationInput (InvariantLowerFiniteCoverR13.Cover
    (N.subgroupOf H) τ hinv))
  (P Q U W : Subgroup N)
  (hLP : H.subgroupOf N ≤ P) (hLQ : H.subgroupOf N ≤ Q)
  (hUP : U ≤ P) (hWQ : W ≤ Q)
  (hLU : (H.subgroupOf N) ⊓ U = ⊥) (hLW : (H.subgroupOf N) ⊓ W = ⊥)
  (hfactorP : ∀ p : P, ∃ l : H.subgroupOf N, ∃ u : U, (p : N) = l * u)
  (hfactorQ : ∀ p : Q, ∃ l : H.subgroupOf N, ∃ w : W, (p : N) = l * w)
  [(U.subgroupOf P).Normal] [(W.subgroupOf Q).Normal]
  (hWP : W ⊓ P = ⊥) (k : ℕ) (hk : 0 < k)
  (hUcard : Nat.card U = k ^ 2) (hWcard : Nat.card W = k ^ 2)
  [Representation.IsIrreducible (Representation.coind P.subtype
    (coordinateScalarExtension (algebraMap cyclotomicClosure ℂ)
      (inflate P (H.subgroupOf N) U hLP hUP hLU hfactorP
        (leviRepresentation H N τ hinv hB))))]

local instance subgroupFintype (S : Subgroup A) : Fintype S := Fintype.ofFinite _

local notation "K" => cyclotomicClosure
local notation "RP" => inflate P (H.subgroupOf N) U hLP hUP hLU hfactorP
  (leviRepresentation H N τ hinv hB)
local notation "Carrier" => Representation.coindV P.subtype RP
local notation "r" => Module.finrank K Carrier
local notation "Basis" => Module.Basis.equivFun (Module.finBasis K Carrier)

variable (hNH : N ⊔ H = ⊤) (s : H →* Equiv.Perm Bool)
  (hP : ∀ h, P.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom =
    if s h false then Q else P)
  (hU : ∀ h, U.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom =
    if s h false then W else U)

local notation "Global" => globalUnit N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW
  hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU

local notation "CV" => Fin (Module.finrank ℂ V) → K
local notation "Normal" => InvariantLowerCyclotomicModelR13.normal
  (N.subgroupOf H) τ hinv hB
local notation "Lower" => InvariantLowerCoefficientOperatorsR13.operator
  (N.subgroupOf H) τ hinv hB
local notation "LowerMatrix" => InvariantLowerCyclotomicModelR13.projective
  (N.subgroupOf H) τ hinv hB
local notation "Upper" => OriginalParabolicCoefficientMatricesR13.upperMatrix
  N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW
  hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU

theorem exists_original_return (F : IntermediateField ℚ ℂ)
    (hτ : characterField τ.character ≤ F)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure F σ) :
    ∃ v : A ⧸ N → Kˣ,
      ∃ S : (Matrix (Fin r) (Fin r) K)ˣ,
      ∃ Tm : (Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) K)ˣ,
        v 1 = 1 ∧
        (∀ a, S * coefficient σ.toRingEquiv (Upper a) =
          scalar (v (QuotientGroup.mk' N a)) * Upper a * S) ∧
        ∀ h : H, Tm * coefficient σ.toRingEquiv (LowerMatrix h) =
          scalar (v (QuotientGroup.mk' N (h : A))) * LowerMatrix h * Tm := by
  obtain ⟨v, T, hT, hv, hl, hu⟩ :=
    OriginalParabolicCoefficientGlobalReturnR13.exists_original_return
      N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ
      hWP k hk hUcard hWcard hNH s hP hU F hτ σ hσ
  let Tc := coindEquiv σ.toRingEquiv T P.subtype RP
    (semilinear_inflate_commutes H N τ hinv hB P U hLP hUP hLU hfactorP
      σ.toRingEquiv T hT)
  let e := LinearEquiv.refl K CV
  have hlow (h : H) : matrixUnit e (Lower h) = LowerMatrix h := by
    apply Units.ext
    change LinearMap.toMatrix' (Lower h : Module.End K CV) = (LowerMatrix h).val
    exact InvariantLowerCoefficientOperatorsR13.operator_matrix (N.subgroupOf H) τ hinv hB h
  refine ⟨v, returnMatrix Basis σ.toRingEquiv Tc, returnMatrix e σ.toRingEquiv T,
    hv, ?_, ?_⟩
  · intro a
    exact unit_return Basis σ.toRingEquiv Tc (Global a)
      (v (QuotientGroup.mk' N a)) (hu a)
  · intro h
    rw [← hlow h]
    exact unit_return e σ.toRingEquiv T (Lower h)
      (v (QuotientGroup.mk' N (h : A))) (hl h)

end Feit.OriginalParabolicCoefficientMatrixReturnR13
