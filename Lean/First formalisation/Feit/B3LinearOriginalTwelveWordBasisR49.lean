import Feit.B3LinearOriginalHLBasisDescentR49
import Feit.B3LinearOriginalAverageWordsR49

/-! The original three averaging operators and published complex HL basis
produce the SAME twelve-word coefficient-field basis. The natural comparison
of words is derived by the actual average calculation, not supplied as a
comparison outcome. This is the full commutant before the selected corner. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalTwelveWordBasisR49
open Representation B3LinearOriginalProjectorR46
open B3LinearOriginalInducedResponseR48 B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalHLBasisDescentR49 B3LinearOriginalAverageWordsR49
open RadicalAverageTranslationR14
open scoped TensorProduct

section Words
variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (rho : Representation k G V) (T : Fin 3 → IntertwiningMap rho rho)

def twelveWords (l : Fin 6 × Bool) : IntertwiningMap rho rho :=
  ![1,T 0,T 1,T 0*T 1,T 1*T 0,T 0*T 1*T 0] l.1 * if l.2 then T 2 else 1

theorem twelveWords_toLinearMap (l : Fin 6 × Bool) :
    (twelveWords rho T l).toLinearMap =
      word (T 0).toLinearMap (T 1).toLinearMap l.1 *
        (if l.2 then (T 2).toLinearMap else 1) := by
  rcases l with ⟨i,b⟩
  fin_cases i <;> cases b <;> rfl
end Words

variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))
  (K : IntermediateField ℚ ℂ)

local instance subgroupFintype : Fintype B := Fintype.ofFinite B
local instance fieldAdd : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance originalAdd : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))

local notation "RK" => fieldInduction B beta hbeta K
local notation "RC" => original B beta

variable
  (TK : Fin 3 → IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (TC : Fin 3 → IntertwiningMap (original B beta) (original B beta))
  (U : Fin 3 → Subgroup G) (n : Fin 3 → G) (c : Fin 3 → K)
  (hTK : ∀ i (v : fieldSpace B beta hbeta K),
    (TK i v).val = c i • theta (K := K) (U i) (n i) v.val)
  (hTC : ∀ i (v : Space B beta),
    (TC i v).val = algebraMap K ℂ (c i) • theta (K := ℂ) (U i) (n i) v.val)
  (bC : Module.Basis (Fin 6 × Bool) ℂ (IntertwiningMap (original B beta) (original B beta)))
  (hHL : ∀ l, bC l = twelveWords (original B beta) TC l)

include hTK hTC hHL in
theorem original_word_comparison (l : Fin 6 × Bool) :
    comparison B beta hbeta K (1 ⊗ₜ[K] twelveWords RK TK l) = bC l := by
  apply IntertwiningMap.toLinearMap_injective RC RC
  change (comparison B beta hbeta K (1 ⊗ₜ[K] twelveWords RK TK l)).toLinearMap = (bC l).toLinearMap
  rw [comparison_one_tmul_toLinearMap,hHL,twelveWords_toLinearMap,twelveWords_toLinearMap]
  exact original_twelve_word_conjugation B beta hbeta K TK TC U n c hTK hTC l

/-- No coefficient-field basis or span is assumed: only the original complex HL basis. -/
def originalBasis : Module.Basis (Fin 6 × Bool) K (IntertwiningMap RK RK) :=
  wholeBasis B beta hbeta K (twelveWords RK TK) bC
    (original_word_comparison B beta hbeta K TK TC U n c hTK hTC bC hHL)

@[simp] theorem originalBasis_apply (l : Fin 6 × Bool) :
    originalBasis B beta hbeta K TK TC U n c hTK hTC bC hHL l = twelveWords RK TK l :=
  wholeBasis_apply B beta hbeta K (twelveWords RK TK) bC
    (original_word_comparison B beta hbeta K TK TC U n c hTK hTC bC hHL) l

include hTK hTC hHL in
theorem original_twelve_span :
    Submodule.span K (Set.range (twelveWords RK TK)) = ⊤ :=
  whole_span B beta hbeta K (twelveWords RK TK) bC
    (original_word_comparison B beta hbeta K TK TC U n c hTK hTC bC hHL)

set_option pp.maxSteps 20000 in
#check originalBasis
set_option pp.maxSteps 20000 in
#check original_twelve_span
end Feit.B3LinearOriginalTwelveWordBasisR49
