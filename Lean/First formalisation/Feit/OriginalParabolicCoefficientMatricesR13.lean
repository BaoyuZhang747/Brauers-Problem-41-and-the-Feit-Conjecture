import Feit.OriginalParabolicCoefficientGlobalR13
import Feit.OriginalParabolicCoefficientTraceR13
import Feit.CoefficientBasisScalarR13

/-! Fixed finite coordinates of the actual global coefficient-field upper.
Its trace is the original induced character, and it shares the lower factor
and the selected full-centralizer scalar. -/
noncomputable section
open scoped Classical
namespace Feit.OriginalParabolicCoefficientMatricesR13
open ParabolicLeviProjectionR13 OriginalParabolicCoefficientModelR13
  OriginalParabolicCoefficientGlobalR13 SemilinearBasisMatrixReturnR13
  CoefficientBasisScalarR13 ProjectiveMatrixDuality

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

def upperMatrix (a : A) : (Matrix (Fin r) (Fin r) K)ˣ :=
  matrixUnit Basis (Global a)

local notation "Upper" => upperMatrix N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW
  hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU

theorem upperMatrix_one : Upper 1 = 1 := by
  unfold upperMatrix
  rw [global_one, map_one]

theorem upperMatrix_affords (χ : Irr N)
    (hχ : (χ : N → ℂ) = inducedCharacterFunction P
      (fun p => τ.character (OrdinaryInductionPacketTotalR6.intersectionEquiv H N
        (projection P (H.subgroupOf N) U hLP hUP hLU hfactorP p)))) (n : N) :
    ((Matrix.trace (Upper (n : A) : Matrix (Fin r) (Fin r) K) : K) : ℂ) = χ n := by
  unfold upperMatrix
  rw [global_normal]
  exact OriginalParabolicCoefficientTraceR13.matrix_affords
    H N τ hinv hB P U hLP hUP hLU hfactorP Basis χ hχ n

variable (hL : ∀ l : H.subgroupOf N, s ⟨((l : N) : A), l.property⟩ = 1)

include hL in
theorem upperMatrix_mul (a b : A) :
    Upper a * Upper b = scalar (quotientFactor N H τ hinv hNH
      (QuotientGroup.mk' N a) (QuotientGroup.mk' N b)) * Upper (a * b) := by
  unfold upperMatrix
  rw [← map_mul, global_mul N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW
    hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU hL,
    map_mul, matrixUnit_scalar]

include hL in
theorem upperMatrix_centralizer_scalar
    (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (c : Subgroup.centralizer (N : Set A))
    (hs : s ⟨(c : A), hC c.property⟩ false = false) :
    Upper (c : A) = scalar
      (InvariantLowerCoefficientScalarR13.centralizerScalar N H τ hinv hB hC c) := by
  unfold upperMatrix
  rw [global_centralizer_scalar N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW
    hfactorP hfactorQ hWP k hk hUcard hWcard hNH s hP hU hL hC c hs,
    matrixUnit_scalar]

theorem lowerMatrix_mul (g h : H) :
    InvariantLowerCyclotomicModelR13.projective (N.subgroupOf H) τ hinv hB g *
      InvariantLowerCyclotomicModelR13.projective (N.subgroupOf H) τ hinv hB h =
    scalar (quotientFactor N H τ hinv hNH
      (QuotientGroup.mk' N (g : A)) (QuotientGroup.mk' N (h : A))) *
      InvariantLowerCyclotomicModelR13.projective (N.subgroupOf H) τ hinv hB (g * h) := by
  rw [quotientFactor_mk]
  exact InvariantLowerCyclotomicModelR13.projective_mul (N.subgroupOf H) τ hinv hB g h

end Feit.OriginalParabolicCoefficientMatricesR13
