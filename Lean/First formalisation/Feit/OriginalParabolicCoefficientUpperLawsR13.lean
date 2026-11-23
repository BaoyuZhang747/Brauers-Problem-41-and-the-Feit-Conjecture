import Feit.OriginalParabolicCoefficientUpperR13
import Feit.CoinducedCoefficientGlueLawsR13
import Feit.InvariantLowerCoefficientScalarR13
import Feit.ModularCyclicExtensionScalar

/-! The actual original coefficient-field upper has the same lower finite
factor, original normal action, covariance and full-centralizer scalar. -/
noncomputable section
open scoped Classical
namespace Feit.OriginalParabolicCoefficientUpperLawsR13
open ParabolicLeviProjectionR13 OriginalParabolicCoefficientModelR13
  InvariantLowerFiniteCoverR13 InvariantLowerCyclotomicModelR13
  InvariantLowerCoefficientOperatorsR13 ModularCyclicExtension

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

variable (s : H →* Equiv.Perm Bool)
  (hP : ∀ h, P.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom =
    if s h false then Q else P)
  (hU : ∀ h, U.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom =
    if s h false then W else U)

local notation "Upper" => OriginalParabolicCoefficientUpperR13.upperUnit
  N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ
  hWP k hk hUcard hWcard s hP hU

theorem upper_normal (l : H.subgroupOf N)
    (hs : s ⟨((l : N) : A), l.property⟩ false = false) :
    Upper ⟨((l : N) : A), l.property⟩ =
      (Representation.coind P.subtype RP).asGroupHom (l : N) := by
  apply Units.ext
  simp only [Representation.asGroupHom_apply]
  unfold OriginalParabolicCoefficientUpperR13.upperUnit
  erw [CoinducedCoefficientUnitsR13.upperUnit_val]
  apply CoinducedCoefficientGlueLawsR13.upper_normal_value (P := P) (ρP := RP) (l := l)
  · exact hs
  · exact OriginalParabolicPairActionR13.action_levi N H l
  · rw [inflate_levi]
    change (operator (N.subgroupOf H) τ hinv hB
      (OrdinaryInductionPacketTotalR6.intersectionEquiv H N l).val : Module.End K CV) =
      normal (N.subgroupOf H) τ hinv hB
        (OrdinaryInductionPacketTotalR6.intersectionEquiv H N l)
    exact operator_normal (N.subgroupOf H) τ hinv hB _

theorem upper_mul (g h : H) :
    Upper g * Upper h =
      scalarUnit (coefficientInclusion (N.subgroupOf H) τ hinv
        (cocycle (N.subgroupOf H) τ hinv
          (QuotientGroup.mk' (N.subgroupOf H) g)
          (QuotientGroup.mk' (N.subgroupOf H) h))) * Upper (g * h) := by
  letI : SMulCommClass K K (Representation.coindV P.subtype RP) :=
    smulCommClass_self K (Representation.coindV P.subtype RP)
  apply Units.ext
  change (Upper g : Module.End K (Representation.coindV P.subtype RP)).comp
      (Upper h : Module.End K (Representation.coindV P.subtype RP)) =
    @SMul.smul K (Module.End K (Representation.coindV P.subtype RP)) _
      (coefficientInclusion (N.subgroupOf H) τ hinv
        (cocycle (N.subgroupOf H) τ hinv
          (QuotientGroup.mk' (N.subgroupOf H) g)
          (QuotientGroup.mk' (N.subgroupOf H) h)) : K)
      (Upper (g * h) : Module.End K (Representation.coindV P.subtype RP))
  unfold OriginalParabolicCoefficientUpperR13.upperUnit
  erw [CoinducedCoefficientUnitsR13.upperUnit_val,
    CoinducedCoefficientUnitsR13.upperUnit_val,
    CoinducedCoefficientUnitsR13.upperUnit_val]
  apply CoinducedCoefficientGlueLawsR13.upper_factor (P := P) (ρP := RP)
  · intro x y
    exact operator_mul (N.subgroupOf H) τ hinv hB x y
  · exact hU

theorem upper_intertwines (h : H) (n : N) :
    Upper h * (Representation.coind P.subtype RP).asGroupHom n =
      (Representation.coind P.subtype RP).asGroupHom
        (conjugationAction N (h : A) n) * Upper h := by
  apply Units.ext
  simp only [Units.val_mul, Representation.asGroupHom_apply]
  unfold OriginalParabolicCoefficientUpperR13.upperUnit
  dsimp only [OriginalParabolicPairActionR13.action, MonoidHom.comp_apply]
  erw [CoinducedCoefficientUnitsR13.upperUnit_val]
  apply LinearMap.ext
  intro f
  apply CoinducedCoefficientGlueR13.upper_right

theorem upper_centralizer_scalar
    (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (c : Subgroup.centralizer (N : Set A))
    (hs : s ⟨(c : A), hC c.property⟩ false = false) :
    Upper ⟨(c : A), hC c.property⟩ = scalarUnit
      (InvariantLowerCoefficientScalarR13.centralizerScalar N H τ hinv hB hC c) := by
  apply Units.ext
  simp only [scalarUnit_coe]
  unfold OriginalParabolicCoefficientUpperR13.upperUnit
  erw [CoinducedCoefficientUnitsR13.upperUnit_val]
  apply CoinducedCoefficientGlueLawsR13.upper_scalar_value (P := P) (ρP := RP)
  · exact hs
  · exact OriginalParabolicPairActionR13.action_centralizer N H _ c.property
  · exact InvariantLowerCoefficientScalarR13.centralizerScalar_operator N H τ hinv hB hC c

end Feit.OriginalParabolicCoefficientUpperLawsR13
