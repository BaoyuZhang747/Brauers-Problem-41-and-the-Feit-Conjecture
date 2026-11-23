import Feit.OriginalParabolicUpperLawsR13
import Feit.SupplementProjectiveExtensionR13
import Feit.CoprimeMultiplicitySourceGeometryR2
import Feit.InvariantProjectiveCocycle

/-! The actual upper units constructed from the original lower system extend
to A=N H. The common factor is transported along the actual quotient
isomorphism; the normal and supplement restrictions and common full-centralizer
scalars are consequences of that construction. -/
noncomputable section
open scoped Classical
namespace Feit.OriginalParabolicGlobalR13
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
local notation "Rho" => Representation.asGroupHom (Representation.coind P.subtype RP)

variable (hNH : N ⊔ H = ⊤)

def quotientFactor (x y : A ⧸ N) : ℂˣ :=
  factor (N.subgroupOf H) τ hinv
    ((CoprimeMultiplicitySourceGeometryR2.quotientEquiv N H hNH).symm x)
    ((CoprimeMultiplicitySourceGeometryR2.quotientEquiv N H hNH).symm y)

theorem quotientFactor_mk (g h : H) :
    quotientFactor N H τ hinv hNH (QuotientGroup.mk' N (g : A))
      (QuotientGroup.mk' N (h : A)) =
    factor (N.subgroupOf H) τ hinv (QuotientGroup.mk' (N.subgroupOf H) g)
      (QuotientGroup.mk' (N.subgroupOf H) h) := by
  unfold quotientFactor
  rw [← CoprimeMultiplicitySourceGeometryR2.quotientEquiv_mk N H hNH g,
    ← CoprimeMultiplicitySourceGeometryR2.quotientEquiv_mk N H hNH h,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

theorem quotientFactor_one_left (x : A ⧸ N) : quotientFactor N H τ hinv hNH 1 x = 1 := by
  simp only [quotientFactor, map_one, factor_one_left]

variable (s : H →* Equiv.Perm Bool)
  (hP : ∀ h, P.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = if s h false then Q else P)
  (hU : ∀ h, U.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = if s h false then W else U)

local notation "Upper" => OriginalParabolicUpperR13.upperUnit N H τ hinv P Q U W
  hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU
local notation "Cover" => CoprimeMultiplicitySourceGeometryR2.factor N H hNH

def globalUnit (a : A) : (Module.End ℂ (Representation.coindV P.subtype RP))ˣ :=
  SupplementProjectiveExtensionR13.extend N H Cover Rho Upper a

local notation "Global" => globalUnit N H τ hinv P Q U W hLP hLQ hUP hWQ hLU hLW
  hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU

variable (hL : ∀ l : H.subgroupOf N, s ⟨((l : N) : A), l.property⟩ = 1)

include hNH hL in
theorem upper_normal_mul (n : N) (hn : (n : A) ∈ H) (h : H) :
    Upper (⟨(n : A), hn⟩ * h) = Rho n * Upper h := by
  apply SupplementProjectiveExtensionR13.supplement_normal_mul N H Rho Upper
    (quotientFactor N H τ hinv hNH) scalarUnit
  · exact quotientFactor_one_left N H τ hinv hNH
  · intro m hm
    apply OriginalParabolicUpperLawsR13.upper_normal N H τ hinv P Q U W
      hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU ⟨m, hm⟩
    rw [hL ⟨m, hm⟩]
    rfl
  · intro g h
    rw [quotientFactor_mk]
    exact OriginalParabolicUpperLawsR13.upper_mul N H τ hinv P Q U W
      hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU g h

theorem global_one : Global 1 = 1 := by
  apply SupplementProjectiveExtensionR13.extend_one
  exact OriginalParabolicUpperLawsR13.upper_one N H τ hinv P Q U W
    hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU

theorem global_normal (n : N) : Global (n : A) = Rho n := by
  apply SupplementProjectiveExtensionR13.extend_normal
  exact OriginalParabolicUpperLawsR13.upper_one N H τ hinv P Q U W
    hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU

include hL in
theorem global_supplement (h : H) : Global (h : A) = Upper h := by
  apply SupplementProjectiveExtensionR13.extend_supplement
  exact upper_normal_mul N H τ hinv P Q U W hLP hLQ hUP hWQ hLU hLW
    hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU hL

include hL in
theorem global_mul (a b : A) :
    Global a * Global b =
      scalarUnit (quotientFactor N H τ hinv hNH
        (QuotientGroup.mk' N a) (QuotientGroup.mk' N b)) * Global (a * b) := by
  apply SupplementProjectiveExtensionR13.extend_mul
  · exact quotientFactor_one_left N H τ hinv hNH
  · intro z n
    exact scalarUnit_commute z (Rho n)
  · intro n hn
    apply OriginalParabolicUpperLawsR13.upper_normal N H τ hinv P Q U W
      hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU ⟨n, hn⟩
    rw [hL ⟨n, hn⟩]
    rfl
  · intro g h
    rw [quotientFactor_mk]
    exact OriginalParabolicUpperLawsR13.upper_mul N H τ hinv P Q U W
      hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU g h
  · exact OriginalParabolicUpperLawsR13.upper_intertwines N H τ hinv P Q U W
      hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU

include hL in
theorem global_normal_supplement (n : N) (h : H) :
    Global ((n : A) * (h : A)) = Rho n * Upper h := by
  apply SupplementProjectiveExtensionR13.extend_normal_supplement
  exact upper_normal_mul N H τ hinv P Q U W hLP hLQ hUP hWQ hLU hLW
    hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU hL

/-- The same scalar occurs on the two actual, possibly differently sized,
carriers. The pair label action is constructed from the original geometry. -/
theorem exists_common_central_scalars
    (hp : ∀ h : H,
      (P.map (Act h).toMonoidHom = P ∧ U.map (Act h).toMonoidHom = U ∧
        Q.map (Act h).toMonoidHom = Q ∧ W.map (Act h).toMonoidHom = W) ∨
      (P.map (Act h).toMonoidHom = Q ∧ U.map (Act h).toMonoidHom = W ∧
        Q.map (Act h).toMonoidHom = P ∧ W.map (Act h).toMonoidHom = U))
    (hC : Subgroup.centralizer (N : Set A) ≤ H) :
    ∃ s : H →* Equiv.Perm Bool,
    ∃ hP : ∀ h, P.map (Act h).toMonoidHom = if s h false then Q else P,
    ∃ hU : ∀ h, U.map (Act h).toMonoidHom = if s h false then W else U,
      (∀ l : H.subgroupOf N, s ⟨((l : N) : A), l.property⟩ = 1) ∧
      ∀ c : Subgroup.centralizer (N : Set A), ∃ z : ℂˣ,
        Lower ⟨(c : A), hC c.property⟩ = scalarUnit z ∧
        globalUnit N H τ hinv P Q U W hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ
          hWP k hk hUcard hWcard hNH s hP hU (c : A) = scalarUnit z := by
  obtain ⟨s, hP, hU, hl, hc⟩ :=
    OriginalParabolicUpperR13.exists_pair_with_common_central_scalars N H τ hinv
      P Q U W hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard hp hC
  refine ⟨s, hP, hU, hl, ?_⟩
  intro c
  obtain ⟨z, hlow, hupp⟩ := hc c
  refine ⟨z, hlow, ?_⟩
  exact (global_supplement N H τ hinv P Q U W hLP hLQ hUP hWQ hLU hLW
    hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU hl
      ⟨(c : A), hC c.property⟩).trans hupp

end Feit.OriginalParabolicGlobalR13
