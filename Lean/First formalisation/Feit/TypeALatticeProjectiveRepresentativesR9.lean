import Feit.TypeALatticeProjectivePointsR8
import Feit.TypeAProjectiveParametersR9
import Feit.SignedSourceRootNormalizationR9

/-! Explicit matrix-diagonal representatives of the native source-cokernel
points. The root is selected by the SAME psi with its signed denominator;
no arbitrary finite generator or exhaustion hypothesis is introduced. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeALatticeProjectiveRepresentativesR9
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8
open TypeADiagonalTorusRepresentationR8 TypeALatticeProjectivePointsR8
variable (I : Type*) [Fintype I] [DecidableEq I] (e : Equiv.Perm I)
variable (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0<k) (b : Bool)
variable (L : Type*) [Field L] (psi : SourceFiniteFieldConventionR5.Convention L p)

local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b
local notation "d" => q^(orderOf e)-1
local notation "f" => TypeADiagonalPeriodR8.characterEnd I e q
local notation "num" => RationalLatticeDenominatorR8.numerator (Character I) f (orderOf e)

include hk in
theorem denominator_ne_zero : d≠0 :=
  SignedPrimeTorusDenominatorR8.denominator_ne_zero p k (orderOf e) hk (orderOf_pos e) b

def signedRoot : Lˣ :=
  RationalFractionalRootsR8.sourceFraction L p psi 1 d
    (denominator_ne_zero I e p k hk b)
    (TypeARationalDiagonalR8.denominator_coprime I e p k hk b)

theorem signedRoot_psi :
    (psi (signedRoot I e p k hk b L psi)).val=SignedComplexRootsR4.root d := by
  simpa only [signedRoot,zpow_one] using
    RationalFractionalRootsR8.sourceFraction_psi L p psi 1 d
      (denominator_ne_zero I e p k hk b)
      (TypeARationalDiagonalR8.denominator_coprime I e p k hk b)

def positiveRoot : Lˣ :=
  RationalFractionalRootsR8.sourceFraction L p psi 1 ((d).natAbs:ℤ)
    (by exact_mod_cast Int.natAbs_ne_zero.mpr (denominator_ne_zero I e p k hk b))
    (by simpa only [Int.natAbs_natCast] using
      TypeARationalDiagonalR8.denominator_coprime I e p k hk b)

theorem positiveRoot_psi :
    (psi (positiveRoot I e p k hk b L psi)).val=SignedComplexRootsR4.root ((d).natAbs:ℤ) := by
  simpa only [positiveRoot,zpow_one] using
    RationalFractionalRootsR8.sourceFraction_psi L p psi 1 ((d).natAbs:ℤ)
      (by exact_mod_cast Int.natAbs_ne_zero.mpr (denominator_ne_zero I e p k hk b))
      (by simpa only [Int.natAbs_natCast] using
        TypeARationalDiagonalR8.denominator_coprime I e p k hk b)

theorem signedRoot_positive :
    signedRoot I e p k hk b L psi=positiveRoot I e p k hk b L psi^(d).sign := by
  simpa only [signedRoot,positiveRoot,mul_one] using
    SignedSourceRootNormalizationR9.sourceFraction_normalize L p psi d 1
      (denominator_ne_zero I e p k hk b)
      (TypeARationalDiagonalR8.denominator_coprime I e p k hk b)

theorem parameter_power_base (i₀ : I) (t : Lˣ) (z : ℤ) (x : Character I) :
    Additive.toMul (TypeAProjectiveParametersR9.parameter I Lˣ (t^z) x)=
      Additive.toMul (TypeAProjectiveParametersR9.parameter I Lˣ t (z • x)) := by
  apply projectiveEvaluation_injective I Lˣ i₀
  apply Multiplicative.toAdd.injective
  apply AddMonoidHom.ext
  intro y
  apply Additive.toMul.injective
  rw [TypeAProjectiveParametersR9.parameter_evaluation,
    TypeAProjectiveParametersR9.parameter_evaluation,map_zsmul,AddMonoidHom.zsmul_apply]
  simp only [zsmul_eq_mul,Int.cast_id,←zpow_mul]

theorem torusPoint_parameter (i₀ : I) (x : Character I) :
    torusPoint I e p k hk b L psi i₀ (QuotientAddGroup.mk' (f-1).range x)=
      Additive.toMul (TypeAProjectiveParametersR9.parameter I Lˣ
        (signedRoot I e p k hk b L psi) (num x)) := by
  apply projectiveEvaluation_injective I Lˣ i₀
  rw [torusPoint_evaluation]
  apply Multiplicative.toAdd.injective
  apply AddMonoidHom.ext
  intro y
  apply Additive.toMul.injective
  apply psi.injective
  apply Subtype.ext
  change (psi (Additive.toMul (characterValue I e p k hk b L psi
    (QuotientAddGroup.mk' (f-1).range x) y))).val=_
  rw [characterValue_mk,TypeAProjectiveParametersR9.parameter_evaluation,map_zpow]
  change SignedComplexRootsR4.root d^(pairing I (num x) y)=
    (psi (signedRoot I e p k hk b L psi)).val^(pairing I (num x) y)
  rw [signedRoot_psi]

theorem torusPoint_representative (i₀ : I) (x : Character I) (a : I→ℤ)
    (ha : classOf I a=num x) :
    torusPoint I e p k hk b L psi i₀ (QuotientAddGroup.mk' (f-1).range x)=
      QuotientGroup.mk' (commonScalar I Lˣ).range
        (fun i=>signedRoot I e p k hk b L psi^a i) := by
  rw [torusPoint_parameter,←ha,TypeAProjectiveParametersR9.parameter_class]

theorem projectivePoint_representative (i₀ : I) (x : Character I) (a : I→ℤ)
    (ha : classOf I a=num x) :
    projectivePoint I e p k hk b L psi i₀ (QuotientAddGroup.mk' (f-1).range x)=
      Matrix.ProjGenLinGroup.mk (ProjectiveDiagonalCentralizerR6.diagonalUnit L I
        (fun i=>signedRoot I e p k hk b L psi^a i)) := by
  change TypeAProjectiveDiagonalEmbeddingR8.embedding I L
    (torusPoint I e p k hk b L psi i₀ (QuotientAddGroup.mk' (f-1).range x))=_
  rw [torusPoint_representative I e p k hk b L psi i₀ x a ha,
    TypeAProjectiveDiagonalEmbeddingR8.embedding_mk]

theorem torusPoint_positive_representative (i₀ : I) (x : Character I) (a : I→ℤ)
    (ha : classOf I a=(d).sign • num x) :
    torusPoint I e p k hk b L psi i₀ (QuotientAddGroup.mk' (f-1).range x)=
      QuotientGroup.mk' (commonScalar I Lˣ).range
        (fun i=>positiveRoot I e p k hk b L psi^a i) := by
  rw [torusPoint_parameter,signedRoot_positive,parameter_power_base I L i₀,
    ←ha,TypeAProjectiveParametersR9.parameter_class]

theorem projectivePoint_positive_representative (i₀ : I) (x : Character I) (a : I→ℤ)
    (ha : classOf I a=(d).sign • num x) :
    projectivePoint I e p k hk b L psi i₀ (QuotientAddGroup.mk' (f-1).range x)=
      Matrix.ProjGenLinGroup.mk (ProjectiveDiagonalCentralizerR6.diagonalUnit L I
        (fun i=>positiveRoot I e p k hk b L psi^a i)) := by
  change TypeAProjectiveDiagonalEmbeddingR8.embedding I L
    (torusPoint I e p k hk b L psi i₀ (QuotientAddGroup.mk' (f-1).range x))=_
  rw [torusPoint_positive_representative I e p k hk b L psi i₀ x a ha,
    TypeAProjectiveDiagonalEmbeddingR8.embedding_mk]

end Feit.TypeALatticeProjectiveRepresentativesR9
