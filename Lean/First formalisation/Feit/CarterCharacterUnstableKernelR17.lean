import Feit.CarterCoefficientSupportLineR16

/-! A kernel at a Levi-normalizing representative is an actual lower
intertwiner. If the original irreducible character changes, this kernel and
every endomorphism supported on its double coset vanish. -/
noncomputable section
namespace Feit.CarterCharacterUnstableKernelR17
open Representation CoinducedSupportEvaluationR16
open CarterCoefficientIntertwinerR15 CarterCoefficientSupportLineR16
open ParabolicLeviProjectionR13

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]
  (L : Subgroup G) (ρ : Representation ℂ L V) [IsIrreducible ρ]
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))

theorem linearMap_eq_zero_of_character_unstable
    (hchar : ¬ ∀ l : L, ρ.character (inverseLeviAction L n hn l) = ρ.character l)
    (T : Module.End ℂ V)
    (hT : ∀ (l : L) (v : V), T (ρ (inverseLeviAction L n hn l) v) = ρ l (T v)) :
    T = 0 := by
  letI : FiniteDimensional ℂ V :=
    ScalarEndomorphismAbsoluteIrreducibilityR2.finiteDimensional_of_irreducible ρ
  let F : IntertwiningMap (ρ.comp (inverseLeviAction L n hn).toMonoidHom) ρ :=
    ⟨T, fun l => LinearMap.ext (hT l)⟩
  by_contra hzero
  have hF : F ≠ 0 := by
    intro h
    exact hzero (congrArg IntertwiningMap.toLinearMap h)
  have hsurj : Function.Surjective F :=
    (IsIrreducible.surjective_or_eq_zero F).resolve_right hF
  have hinj : Function.Injective F :=
    (LinearMap.injective_iff_surjective (f := T)).mpr hsurj
  have hc := Representation.char_iso (F.ofBijective ⟨hinj, hsurj⟩)
  apply hchar
  intro l
  exact congrFun hc l

variable (P U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal]

local notation "X" => inflate P L U hLP hUP hdis hfactor ρ
local notation "R" => coind P.subtype X

theorem kernel_eq_zero_of_character_unstable
    (hchar : ¬ ∀ l : L, ρ.character (inverseLeviAction L n hn l) = ρ.character l)
    (A : IntertwiningMap R R) : kernel P X A n = 0 :=
  linearMap_eq_zero_of_character_unstable L ρ n hn hchar (kernel P X A n)
    (kernel_levi_covariance P L U hLP hUP hdis hfactor ρ n hn A)

theorem eq_zero_of_support_of_character_unstable
    (hchar : ¬ ∀ l : L, ρ.character (inverseLeviAction L n hn l) = ρ.character l)
    (A : IntertwiningMap R R)
    (hA : ∀ v x, (¬ ∃ p : P, ∃ q : P, x = (p : G) * n * (q : G)) →
      kernel P X A x v = 0) : A = 0 := by
  apply hom_ext_of_doubleCoset P X n A 0 hA
  · intro v x hx
    rfl
  · have hk := kernel_eq_zero_of_character_unstable L ρ n hn P U hLP hUP hdis hfactor
      hchar A
    exact hk.trans (by rfl)

end Feit.CarterCharacterUnstableKernelR17
