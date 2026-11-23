import Feit.OriginalParabolicCoefficientUpperLawsR13
import Feit.SupplementProjectiveExtensionR13
import Feit.CoprimeMultiplicitySourceGeometryR2

/-! The same original coefficient-field upper extends to A=N H. The finite
lower cocycle is transported along the actual quotient equivalence. -/
noncomputable section
open scoped Classical
namespace Feit.OriginalParabolicCoefficientGlobalR13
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

local notation "Rho" => Representation.asGroupHom (Representation.coind P.subtype RP)

variable (hNH : N ⊔ H = ⊤)

def quotientCocycle : NormalizedCentralCocycle (A ⧸ N)
    (Coefficients (N.subgroupOf H) τ hinv) where
  toFun x y := cocycle (N.subgroupOf H) τ hinv
    ((CoprimeMultiplicitySourceGeometryR2.quotientEquiv N H hNH).symm x)
    ((CoprimeMultiplicitySourceGeometryR2.quotientEquiv N H hNH).symm y)
  one_left x := by
    rw [map_one]
    exact (cocycle (N.subgroupOf H) τ hinv).one_left _
  one_right x := by
    rw [map_one]
    exact (cocycle (N.subgroupOf H) τ hinv).one_right _
  cocycle x y z := by
    simp only [map_mul]
    exact (cocycle (N.subgroupOf H) τ hinv).cocycle _ _ _

theorem quotientCocycle_mk (g h : H) :
    quotientCocycle N H τ hinv hNH (QuotientGroup.mk' N (g : A))
      (QuotientGroup.mk' N (h : A)) =
    cocycle (N.subgroupOf H) τ hinv (QuotientGroup.mk' (N.subgroupOf H) g)
      (QuotientGroup.mk' (N.subgroupOf H) h) := by
  change cocycle (N.subgroupOf H) τ hinv _ _ = _
  rw [← CoprimeMultiplicitySourceGeometryR2.quotientEquiv_mk N H hNH g,
    ← CoprimeMultiplicitySourceGeometryR2.quotientEquiv_mk N H hNH h,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

def quotientFactor (x y : A ⧸ N) : Kˣ :=
  coefficientInclusion (N.subgroupOf H) τ hinv (quotientCocycle N H τ hinv hNH x y)

theorem quotientFactor_mk (g h : H) :
    quotientFactor N H τ hinv hNH (QuotientGroup.mk' N (g : A))
      (QuotientGroup.mk' N (h : A)) =
    coefficientInclusion (N.subgroupOf H) τ hinv
      (cocycle (N.subgroupOf H) τ hinv (QuotientGroup.mk' (N.subgroupOf H) g)
        (QuotientGroup.mk' (N.subgroupOf H) h)) := by
  unfold quotientFactor
  rw [quotientCocycle_mk]

theorem quotientFactor_one_left (x : A ⧸ N) :
    quotientFactor N H τ hinv hNH 1 x = 1 := by
  unfold quotientFactor
  rw [(quotientCocycle N H τ hinv hNH).one_left, map_one]

variable (s : H →* Equiv.Perm Bool)
  (hP : ∀ h, P.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom =
    if s h false then Q else P)
  (hU : ∀ h, U.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom =
    if s h false then W else U)

local notation "Upper" => OriginalParabolicCoefficientUpperR13.upperUnit
  N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ
  hWP k hk hUcard hWcard s hP hU
local notation "Cover" => CoprimeMultiplicitySourceGeometryR2.factor N H hNH

def globalUnit (a : A) : (Module.End K (Representation.coindV P.subtype RP))ˣ :=
  SupplementProjectiveExtensionR13.extend N H Cover Rho Upper a

local notation "Global" => globalUnit N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW
  hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU

variable (hL : ∀ l : H.subgroupOf N, s ⟨((l : N) : A), l.property⟩ = 1)

include hNH hL in
theorem upper_normal_mul (n : N) (hn : (n : A) ∈ H) (h : H) :
    Upper (⟨(n : A), hn⟩ * h) = Rho n * Upper h := by
  apply SupplementProjectiveExtensionR13.supplement_normal_mul N H Rho Upper
    (quotientFactor N H τ hinv hNH) scalarUnit
  · exact quotientFactor_one_left N H τ hinv hNH
  · intro m hm
    apply OriginalParabolicCoefficientUpperLawsR13.upper_normal N H τ hinv hB P Q U W
      hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU ⟨m, hm⟩
    rw [hL ⟨m, hm⟩]
    rfl
  · intro g h
    rw [quotientFactor_mk]
    exact OriginalParabolicCoefficientUpperLawsR13.upper_mul N H τ hinv hB P Q U W
      hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU g h

theorem global_one : Global 1 = 1 := by
  apply SupplementProjectiveExtensionR13.extend_one
  exact OriginalParabolicCoefficientUpperR13.upper_one N H τ hinv hB P Q U W
    hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU

theorem global_normal (n : N) : Global (n : A) = Rho n := by
  apply SupplementProjectiveExtensionR13.extend_normal
  exact OriginalParabolicCoefficientUpperR13.upper_one N H τ hinv hB P Q U W
    hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU

include hL in
theorem global_supplement (h : H) : Global (h : A) = Upper h := by
  apply SupplementProjectiveExtensionR13.extend_supplement
  exact upper_normal_mul N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW
    hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU hL

include hL in
theorem global_mul (a b : A) :
    Global a * Global b = scalarUnit (quotientFactor N H τ hinv hNH
      (QuotientGroup.mk' N a) (QuotientGroup.mk' N b)) * Global (a * b) := by
  apply SupplementProjectiveExtensionR13.extend_mul
  · exact quotientFactor_one_left N H τ hinv hNH
  · intro z n
    exact scalarUnit_commute z (Rho n)
  · intro n hn
    apply OriginalParabolicCoefficientUpperLawsR13.upper_normal N H τ hinv hB P Q U W
      hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU ⟨n, hn⟩
    rw [hL ⟨n, hn⟩]
    rfl
  · intro g h
    rw [quotientFactor_mk]
    exact OriginalParabolicCoefficientUpperLawsR13.upper_mul N H τ hinv hB P Q U W
      hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU g h
  · exact OriginalParabolicCoefficientUpperLawsR13.upper_intertwines N H τ hinv hB P Q U W
      hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ hWP k hk hUcard hWcard s hP hU

include hL in
theorem global_normal_supplement (n : N) (h : H) :
    Global ((n : A) * (h : A)) = Rho n * Upper h := by
  apply SupplementProjectiveExtensionR13.extend_normal_supplement
  exact upper_normal_mul N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW
    hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU hL

include hL in
theorem global_centralizer_scalar
    (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (c : Subgroup.centralizer (N : Set A))
    (hs : s ⟨(c : A), hC c.property⟩ false = false) :
    Global (c : A) = scalarUnit
      (InvariantLowerCoefficientScalarR13.centralizerScalar N H τ hinv hB hC c) := by
  have hg := global_supplement N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW
    hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU hL ⟨(c : A), hC c.property⟩
  exact hg.trans (OriginalParabolicCoefficientUpperLawsR13.upper_centralizer_scalar
    N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ
    hWP k hk hUcard hWcard s hP hU hC c hs)

end Feit.OriginalParabolicCoefficientGlobalR13
