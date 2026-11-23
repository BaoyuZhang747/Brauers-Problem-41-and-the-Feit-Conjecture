import Feit.CoinducedRadicalIntertwinerR12
import Feit.SchurScalar
import Feit.GaloisInduction

/-! The reverse composite of the actual radical sums is determined by its
trace and Schur's lemma. No scalar-composite or normalization equation is
assumed. The subgroup/cardinality data are the original parabolic data. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CoinducedRadicalScalarR12
open FiniteFunctionRadicalTraceR12 CoinducedRadicalIntertwinerR12

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem finrank_coind (P : Subgroup G) (ρ : Representation ℂ P V) :
    (Module.finrank ℂ (Representation.coindV P.subtype ρ) : ℂ) =
      (Nat.card G : ℂ) / (Nat.card P : ℂ) * (Module.finrank ℂ V : ℂ) := by
  calc
    _ = (Representation.coind P.subtype ρ).character 1 :=
      (Representation.char_one _).symm
    _ = inducedCharacterFunction P ρ.character 1 :=
      congrFun (coind_character_eq_inducedCharacterFunction P ρ) 1
    _ = _ := by
      rw [← inducedCharacterFunctionOver_complex_eq,
        inducedCharacterFunctionOver_one, Representation.char_one]

theorem reverse_comp (P Q L U W : Subgroup G)
    (ρP : Representation ℂ P V) (ρQ : Representation ℂ Q V)
    (hLP : L ≤ P) (hLQ : L ≤ Q) (hUP : U ≤ P) (hWQ : W ≤ Q)
    (hnormU : L ≤ Subgroup.normalizer (U : Set G)) (hnormW : L ≤ Subgroup.normalizer (W : Set G))
    (hfactorP : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = (l : G) * (u : G))
    (hfactorQ : ∀ q : Q, ∃ l : L, ∃ w : W, (q : G) = (l : G) * (w : G))
    (hcommon : ∀ l : L, ρP (Subgroup.inclusion hLP l) =
      ρQ (Subgroup.inclusion hLQ l))
    (hkernelP : ∀ u : U, ρP (Subgroup.inclusion hUP u) = 1)
    (hkernelQ : ∀ w : W, ρQ (Subgroup.inclusion hWQ w) = 1)
    (hWP : W ⊓ P = ⊥) [Representation.IsIrreducible (Representation.coind P.subtype ρP)] :
    (transfer Q P L U ρQ ρP hLQ hLP hUP hnormU hfactorP
      (fun l => (hcommon l).symm) hkernelP).toLinearMap.comp
      (transfer P Q L W ρP ρQ hLP hLQ hWQ hnormW hfactorQ hcommon hkernelQ).toLinearMap =
        (Nat.card U : ℂ) • (1 : Module.End ℂ (Representation.coindV P.subtype ρP)) := by
  let F := transfer P Q L W ρP ρQ hLP hLQ hWQ hnormW hfactorQ hcommon hkernelQ
  let B := transfer Q P L U ρQ ρP hLQ hLP hUP hnormU hfactorP
    (fun l => (hcommon l).symm) hkernelP
  let A := B.toLinearMap.comp F.toLinearMap
  change A = _
  obtain ⟨a, ha, _⟩ := scalar_intertwining_unique
    (Representation.coind P.subtype ρP) (B.comp F)
  have hA : A = a • (1 : Module.End ℂ (Representation.coindV P.subtype ρP)) :=
    congrArg Representation.IntertwiningMap.toLinearMap ha
  have hamb : (Representation.coindV P.subtype ρP).subtype.comp
      (A.comp (inductionProjection P ρP)) = ambient P U W ρP := by
    apply LinearMap.ext
    intro f
    funext x
    rfl
  have ht : LinearMap.trace ℂ (G → V)
      ((Representation.coindV P.subtype ρP).subtype.comp (A.comp (inductionProjection P ρP))) =
      LinearMap.trace ℂ (Representation.coindV P.subtype ρP) A := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, inductionProjection_subtype]
    rfl
  have hρ : ∀ p : P, (p : G) ∈ U → ρP p = 1 := by
    intro p hp
    exact hkernelP ⟨p.val, hp⟩
  have htrace : LinearMap.trace ℂ (Representation.coindV P.subtype ρP) A =
      (Nat.card U : ℂ) * (Module.finrank ℂ (Representation.coindV P.subtype ρP) : ℂ) := by
    rw [← ht, hamb, trace_ambient P U W hUP hWP ρP hρ, finrank_coind]
    ring
  haveI : Nontrivial (Representation.coind P.subtype ρP).asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (Representation.coind P.subtype ρP).asModule
  haveI : Nontrivial (Representation.coindV P.subtype ρP) :=
    (Representation.coind P.subtype ρP).asModuleEquiv.symm.toEquiv.nontrivial
  have hpos : 0 < Module.finrank ℂ (Representation.coindV P.subtype ρP) :=
    Module.finrank_pos
  have hd : (Module.finrank ℂ (Representation.coindV P.subtype ρP) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos.ne'
  have hs := congrArg (LinearMap.trace ℂ (Representation.coindV P.subtype ρP)) hA
  rw [htrace, map_smul, LinearMap.trace_one, smul_eq_mul] at hs
  have he : a = (Nat.card U : ℂ) := (mul_right_cancel₀ hd hs).symm
  simpa only [he] using hA

end Feit.CoinducedRadicalScalarR12
