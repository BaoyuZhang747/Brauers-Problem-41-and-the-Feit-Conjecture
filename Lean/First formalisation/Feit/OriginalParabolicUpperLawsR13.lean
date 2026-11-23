import Feit.OriginalParabolicUpperR13
import Feit.InvariantProjectiveFactor

/-! The actual upper units restrict to the original normal-Levi action and
have the same quotient factor as the single original lower projective system.
Their covariance is the literal right action on the coinduced carrier. -/
noncomputable section
open scoped Classical
namespace Feit.OriginalParabolicUpperLawsR13
open ParabolicLeviProjectionR13 OriginalParabolicCoefficientCovarianceR13
  InvariantCharacterIntertwiners CyclicIrreducibleExtension

variable {A V : Type} [Group A] [Fintype A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (N H : Subgroup A) [N.Normal]
  (τ : Representation ℂ (N.subgroupOf H) V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : N.subgroupOf H,
    τ.character (conjugationAction (N.subgroupOf H) h l) = τ.character l)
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
    (inflate P (H.subgroupOf N) U hLP hUP hLU hfactorP (leviRepresentation H N τ)))]

local instance subgroupFintype (S : Subgroup A) : Fintype S := Fintype.ofFinite _

local notation "RP" => inflate P (H.subgroupOf N) U hLP hUP hLU hfactorP
  (leviRepresentation H N τ)
local notation "Act" => OriginalParabolicPairActionR13.action N H
local notation "Lower" => projective (N.subgroupOf H) τ hinv

variable (s : H →* Equiv.Perm Bool)
  (hP : ∀ h, P.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = if s h false then Q else P)
  (hU : ∀ h, U.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = if s h false then W else U)

local notation "Upper" => OriginalParabolicUpperR13.upperUnit N H τ hinv P Q U W
  hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU

theorem upper_one : Upper 1 = 1 := by
  unfold OriginalParabolicUpperR13.upperUnit
  apply CoinducedRadicalGlueUnitsR13.upperUnit_one
  exact projective_one (N.subgroupOf H) τ hinv

theorem upper_normal (l : H.subgroupOf N)
    (hs : s ⟨((l : N) : A), l.property⟩ false = false) :
    Upper ⟨((l : N) : A), l.property⟩ =
      (Representation.coind P.subtype RP).asGroupHom (l : N) := by
  unfold OriginalParabolicUpperR13.upperUnit
  apply CoinducedRadicalGlueUnitsR13.upperUnit_normal (P := P) (ρP := RP) (l := l)
  · exact hs
  · exact OriginalParabolicPairActionR13.action_levi N H l
  · rw [inflate_levi]
    change (projective (N.subgroupOf H) τ hinv
      (OrdinaryInductionPacketTotalR6.intersectionEquiv H N l).val : Module.End ℂ V) =
        τ (OrdinaryInductionPacketTotalR6.intersectionEquiv H N l)
    rw [projective_normal, Representation.asGroupHom_apply]

theorem upper_mul (g h : H) :
    Upper g * Upper h =
      scalarUnit (factor (N.subgroupOf H) τ hinv
        (QuotientGroup.mk' (N.subgroupOf H) g)
        (QuotientGroup.mk' (N.subgroupOf H) h)) * Upper (g * h) := by
  have hq (g h : H) : (Lower g : Module.End ℂ V).comp (Lower h : Module.End ℂ V) =
      (factor (N.subgroupOf H) τ hinv
        (QuotientGroup.mk' (N.subgroupOf H) g)
        (QuotientGroup.mk' (N.subgroupOf H) h) : ℂ) • (Lower (g * h) : Module.End ℂ V) := by
    have hv := congrArg (fun z : (Module.End ℂ V)ˣ => (z : Module.End ℂ V))
      (projective_mul (N.subgroupOf H) τ hinv g h)
    simpa only [Units.val_mul, scalarUnit_coe, smul_mul_assoc, one_mul,
      Module.End.mul_eq_comp] using hv
  apply Units.ext
  simp only [Units.val_mul, scalarUnit_coe, smul_mul_assoc, one_mul]
  unfold OriginalParabolicUpperR13.upperUnit
  apply CoinducedRadicalGlueUnitsR13.upperUnit_factor (P := P) (ρP := RP)
  · exact hq
  · exact hU

theorem upper_intertwines (h : H) (n : N) :
    Upper h * (Representation.coind P.subtype RP).asGroupHom n =
      (Representation.coind P.subtype RP).asGroupHom
        (conjugationAction N (h : A) n) * Upper h := by
  apply Units.ext
  simp only [Units.val_mul, Representation.asGroupHom_apply]
  unfold OriginalParabolicUpperR13.upperUnit
  dsimp only [OriginalParabolicPairActionR13.action, MonoidHom.comp_apply]
  erw [CoinducedRadicalGlueUnitsR13.upperUnit_val]
  apply LinearMap.ext
  intro f
  apply CoinducedRadicalGlueOperatorsR13.upper_right

end Feit.OriginalParabolicUpperLawsR13
