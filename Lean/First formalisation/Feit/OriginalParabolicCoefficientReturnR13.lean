import Feit.OriginalParabolicCoefficientUpperR13
import Feit.InvariantLowerCharacterFieldReturnR13

/-! One original lower-field return acts on the actual upper coefficient
carrier with the identical quotient cochain. Both actions use the same
constructed lower model; no second upper realization or trace-fixed input. -/
noncomputable section
open scoped Classical
namespace Feit.OriginalParabolicCoefficientReturnR13
open ParabolicLeviProjectionR13 OriginalParabolicCoefficientModelR13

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
local notation "CV" => Fin (Module.finrank ℂ V) → K

local notation "RP" => inflate P (H.subgroupOf N) U hLP hUP hLU hfactorP
  (leviRepresentation H N τ hinv hB)
local notation "RQ" => inflate Q (H.subgroupOf N) W hLQ hWQ hLW hfactorQ
  (leviRepresentation H N τ hinv hB)
local notation "Act" => OriginalParabolicPairActionR13.action N H
local notation "Lower" => InvariantLowerCoefficientOperatorsR13.operator
  (N.subgroupOf H) τ hinv hB

local notation "Normal" => InvariantLowerCyclotomicModelR13.normal
  (N.subgroupOf H) τ hinv hB

variable (s : H →* Equiv.Perm Bool)
  (hP : ∀ h, P.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom =
    if s h false then Q else P)
  (hU : ∀ h, U.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom =
    if s h false then W else U)

local notation "Upper" => OriginalParabolicCoefficientUpperR13.upperUnit
  N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ
  hWP k hk hUcard hWcard s hP hU

theorem upperUnit_return (γ : K ≃+* K)
    (T : CV ≃ₛₗ[RingHomClass.toRingHom γ] CV)
    (hT : ∀ l x, T (Normal l x) = Normal l (T x))
    (v : H → Kˣ)
    (hq : ∀ h x, T ((Lower h : Module.End K CV) x) =
      (v h : K) • (Lower h : Module.End K CV) (T x))
    (h : H) (f : Representation.coindV P.subtype RP) :
    CoinducedSemilinearReturnR13.coindEquiv γ T P.subtype RP
      (semilinear_inflate_commutes H N τ hinv hB P U hLP hUP hLU hfactorP γ T hT)
      ((Upper h : Module.End K (Representation.coindV P.subtype RP)) f) =
      (v h : K) • (Upper h : Module.End K (Representation.coindV P.subtype RP))
        (CoinducedSemilinearReturnR13.coindEquiv γ T P.subtype RP
          (semilinear_inflate_commutes H N τ hinv hB P U hLP hUP hLU hfactorP γ T hT) f) := by
  unfold OriginalParabolicCoefficientUpperR13.upperUnit
  apply CoinducedCoefficientUnitsR13.upperUnit_return
  exact hq

theorem exists_original_return (F : IntermediateField ℚ ℂ)
    (hτ : characterField τ.character ≤ F)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure F σ) :
    ∃ v : H ⧸ N.subgroupOf H → Kˣ,
      ∃ T : CV ≃ₛₗ[RingHomClass.toRingHom σ.toRingEquiv] CV,
      ∃ hT : ∀ l x, T (Normal l x) = Normal l (T x),
        v 1 = 1 ∧
        (∀ h x, T ((Lower h : Module.End K CV) x) =
          (v (QuotientGroup.mk' (N.subgroupOf H) h) : K) •
            (Lower h : Module.End K CV) (T x)) ∧
        ∀ h (f : Representation.coindV P.subtype RP),
          CoinducedSemilinearReturnR13.coindEquiv σ.toRingEquiv T P.subtype RP
            (semilinear_inflate_commutes H N τ hinv hB P U hLP hUP hLU hfactorP
              σ.toRingEquiv T hT)
            ((Upper h : Module.End K (Representation.coindV P.subtype RP)) f) =
          (v (QuotientGroup.mk' (N.subgroupOf H) h) : K) •
            (Upper h : Module.End K (Representation.coindV P.subtype RP))
              (CoinducedSemilinearReturnR13.coindEquiv σ.toRingEquiv T P.subtype RP
                (semilinear_inflate_commutes H N τ hinv hB P U hLP hUP hLU hfactorP
                  σ.toRingEquiv T hT) f) := by
  obtain ⟨v, T, hv, hT, hq⟩ :=
    InvariantLowerCharacterFieldReturnR13.exists_operator_return_of_characterField_le
      (N.subgroupOf H) τ hinv hB F hτ σ hσ
  refine ⟨v, T, hT, hv, hq, ?_⟩
  intro h f
  exact upperUnit_return N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW
    hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU σ.toRingEquiv T hT
    (fun z => v (QuotientGroup.mk' (N.subgroupOf H) z)) hq h f

end Feit.OriginalParabolicCoefficientReturnR13
