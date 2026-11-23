import Feit.TypeA4PairAdjacentWeylBraidR22
import Feit.TypeA4PairOrthogonalWeylCommutationR22
import Feit.TypeA4PairCorootTorusR21
import Feit.TypeA4PairWordTorusConjugationR21
import Feit.TypeA4PairWordRootTransportR22

/-! Local, checked word reductions for the actual original simple units.
Deleting two equal letters records their actual coroot at minus one.
The chronological prefix transports that character; no Coxeter-presentation
or independent sign compatibility is assumed. WORK, not yet compiled. -/
noncomputable section
namespace Feit.TypeA4PairTorusWordReductionR22
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairE8ReflectionsR20
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairSignedWeylActionR21
open TypeA4PairTorusMatricesR21 TypeA4PairCorootTorusR21
open TypeA4PairQuarterTurnUnitR21 TypeA4PairWeylTorusConjugationR21
open TypeA4PairWordRootTransportR22
open TypeA4PairAdjacentWeylBraidR22 TypeA4PairOrthogonalWeylCommutationR22

attribute [local instance] rootFintype

abbrev Coeff := Fin 8 → ℤ
abbrev Word := List (Fin 8)
abbrev State := Word × Coeff

inductive Move where
  | commute | braid | cancel

abbrev Command := Move × ℕ

def reflectCoeff (c : Coeff) (i : Fin 8) : Coeff :=
  fun j => c j - c i * CartanMatrix.E₈ i j

def localStep : Move → Word → Option State
  | .commute, i :: j :: w =>
      if CartanMatrix.E₈ i j = 0 then some (j :: i :: w, 0) else none
  | .braid, i :: j :: l :: w =>
      if i = l ∧ CartanMatrix.E₈ i j = -1 then some (j :: i :: j :: w, 0) else none
  | .cancel, i :: j :: w =>
      if i = j then some (w, fun a => CartanMatrix.E₈ i a) else none
  | _, _ => none

def step : ℕ → Move → Word → Option State
  | 0, op, w => localStep op w
  | _ + 1, _, [] => none
  | n + 1, op, i :: w =>
      (step n op w).map fun s => (i :: s.1, reflectCoeff s.2 i)

def advance (cmd : Command) (s : State) : Option State :=
  (step cmd.2 cmd.1 s.1).map fun t => (t.1, t.2 + s.2)

def run : List Command → State → Option State
  | [], s => some s
  | cmd :: cs, s => (advance cmd s).bind (run cs)

open scoped Classical

variable (k : Type*) [CommRing k]

def signPoint (c : Coeff) : glued →+ Additive kˣ :=
  (rootBasis.constr ℤ (fun j => Additive.ofMul ((-1 : kˣ) ^ c j))).toAddMonoidHom

theorem signPoint_basis (c : Coeff) (j : Fin 8) :
    signPoint k c (rootBasis j) = Additive.ofMul ((-1 : kˣ) ^ c j) :=
  rootBasis.constr_basis ℤ _ j

theorem point_ext {s t : glued →+ Additive kˣ}
    (h : ∀ j, s (rootBasis j) = t (rootBasis j)) : s = t := by
  apply AddMonoidHom.toIntLinearMap_injective
  exact rootBasis.ext h

theorem signPoint_zero : signPoint k 0 = 0 := by
  apply point_ext k
  intro j
  rw [signPoint_basis]
  change Additive.ofMul ((-1 : kˣ) ^ (0 : ℤ)) = 0
  simp

theorem signPoint_add (a b : Coeff) :
    signPoint k (a + b) = signPoint k a + signPoint k b := by
  apply point_ext k
  intro j
  simp only [AddMonoidHom.add_apply, signPoint_basis, Pi.add_apply]
  apply Additive.toMul.injective
  exact zpow_add (-1 : kˣ) (a j) (b j)

theorem signPoint_double (a : Coeff) :
    signPoint k (fun j => 2 * a j) = 0 := by
  apply point_ext k
  intro j
  rw [signPoint_basis]
  apply Additive.toMul.injective
  change (-1 : kˣ) ^ (2 * a j) = 1
  have htwo : (-1 : kˣ) ^ (2 : ℤ) = 1 := by
    apply Units.ext
    simp
  rw [zpow_mul, htwo, one_zpow]

theorem signPoint_reflect (c : Coeff) (i : Fin 8) :
    signPoint k (reflectCoeff c i) =
      (signPoint k c).comp (simpleReflection i).toLinearMap.toAddMonoidHom := by
  apply point_ext k
  intro j
  change signPoint k (reflectCoeff c i) (rootBasis j) =
    signPoint k c (simpleReflection i (rootBasis j))
  rw [simpleReflection_basis, map_sub, map_zsmul,
    signPoint_basis, signPoint_basis, signPoint_basis]
  apply Additive.toMul.injective
  change (-1 : kˣ) ^ (c j - c i * CartanMatrix.E₈ i j) =
    (-1 : kˣ) ^ c j * (((-1 : kˣ) ^ c i) ^ CartanMatrix.E₈ i j)⁻¹
  rw [zpow_sub, zpow_mul]

theorem signPoint_coroot (i : Fin 8) :
    signPoint k (fun j => CartanMatrix.E₈ i j) =
      corootPoint k (basisRoot i) (-1) := by
  apply point_ext k
  intro j
  rw [signPoint_basis]
  apply Additive.toMul.injective
  change (-1 : kˣ) ^ CartanMatrix.E₈ i j =
    (-1 : kˣ) ^ pairingHom (rootBasis i) (rootBasis j)
  rw [pairingHom_basis]

theorem localStep_sound (op : Move) (w v : Word) (c : Coeff)
    (h : localStep op w = some (v, c)) :
    wordUnit k w = wordUnit k v * torusUnit k (signPoint k c) := by
  cases op with
  | commute =>
      cases w with
      | nil => simp [localStep] at h
      | cons i w =>
          cases w with
          | nil => simp [localStep] at h
          | cons j w =>
              by_cases hc : CartanMatrix.E₈ i j = 0
              · simp only [localStep, if_pos hc, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hp : pairingHom (basisRoot i).val (basisRoot j).val = 0 :=
                  (pairingHom_basis i j).trans hc
                simpa only [wordUnit_cons, signPoint_zero, torusUnit_zero,
                  mul_one, mul_assoc] using congrArg (fun u => wordUnit k w * u)
                    (simpleUnit_commute k i j hp).symm
              · simp only [localStep, if_neg hc] at h
                cases h
  | braid =>
      cases w with
      | nil => simp [localStep] at h
      | cons i w =>
          cases w with
          | nil => simp [localStep] at h
          | cons j w =>
              cases w with
              | nil => simp [localStep] at h
              | cons l w =>
                  by_cases hc : i = l ∧ CartanMatrix.E₈ i j = -1
                  · simp only [localStep, if_pos hc, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have hij := hc.2
                    have hil := hc.1
                    subst l
                    have hp : pairingHom (basisRoot i).val (basisRoot j).val = -1 :=
                      (pairingHom_basis i j).trans hij
                    simpa only [wordUnit_cons, signPoint_zero, torusUnit_zero,
                      mul_one, mul_assoc] using congrArg (fun u => wordUnit k w * u)
                        (simpleUnit_braid k i j hp)
                  · simp only [localStep, if_neg hc] at h
                    cases h
  | cancel =>
      cases w with
      | nil => simp [localStep] at h
      | cons i w =>
          cases w with
          | nil => simp [localStep] at h
          | cons j w =>
              by_cases hc : i = j
              · have hout : (w, fun a => CartanMatrix.E₈ i a) = (v, c) := by
                  exact Option.some.inj (by simpa only [localStep, if_pos hc] using h)
                have hv : w = v := congrArg Prod.fst hout
                have hc' : (fun a => CartanMatrix.E₈ i a) = c := congrArg Prod.snd hout
                rw [← hv, ← hc', ← hc, wordUnit_cons, wordUnit_cons, signPoint_coroot]
                change wordUnit k w * simpleUnit k i * simpleUnit k i =
                  wordUnit k w * corootUnit k (basisRoot i) (-1)
                rw [mul_assoc, ← pow_two, simpleUnit_sq_coroot]
              · simp only [localStep, if_neg hc] at h
                cases h

theorem step_sound (pos : ℕ) (op : Move) (w v : Word) (c : Coeff)
    (h : step pos op w = some (v, c)) :
    wordUnit k w = wordUnit k v * torusUnit k (signPoint k c) := by
  induction pos generalizing w v c with
  | zero => exact localStep_sound k op w v c h
  | succ pos ih =>
      cases w with
      | nil => simp [step] at h
      | cons i w =>
          cases ht : step pos op w with
          | none =>
              simp only [step, ht, Option.map_none] at h
              cases h
          | some s =>
              rcases s with ⟨v', c'⟩
              simp only [step, ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              rw [wordUnit_cons, wordUnit_cons, ih w v' c' ht]
              calc
                (wordUnit k v' * torusUnit k (signPoint k c')) * simpleUnit k i =
                    (wordUnit k v' * simpleUnit k i) *
                      ((simpleUnit k i)⁻¹ * torusUnit k (signPoint k c') * simpleUnit k i) := by
                        simp only [mul_assoc, mul_inv_cancel_left]
                _ = (wordUnit k v' * simpleUnit k i) *
                    torusUnit k (signPoint k (reflectCoeff c' i)) := by
                      rw [simpleUnit_inv_torus_conjugation, ← signPoint_reflect]

def stateValue (s : State) : (Matrix Index Index k)ˣ :=
  wordUnit k s.1 * torusUnit k (signPoint k s.2)

theorem advance_sound (cmd : Command) (s t : State) (h : advance cmd s = some t) :
    stateValue k s = stateValue k t := by
  rcases s with ⟨w, c⟩
  cases hs : step cmd.2 cmd.1 w with
  | none =>
      simp only [advance, hs, Option.map_none] at h
      cases h
  | some u =>
      rcases u with ⟨v, d⟩
      simp only [advance, hs, Option.map_some, Option.some.injEq] at h
      subst t
      change wordUnit k w * torusUnit k (signPoint k c) =
        wordUnit k v * torusUnit k (signPoint k (d + c))
      rw [step_sound k cmd.2 cmd.1 w v d hs, signPoint_add, torusUnit_add, mul_assoc]

theorem run_sound (cs : List Command) (s t : State) (h : run cs s = some t) :
    stateValue k s = stateValue k t := by
  induction cs generalizing s with
  | nil =>
      simp only [run, Option.some.injEq] at h
      subst t
      rfl
  | cons cmd cs ih =>
      cases hs : advance cmd s with
      | none =>
          simp only [run, hs, Option.bind_none] at h
          cases h
      | some u =>
          simp only [run, hs, Option.bind_some] at h
          exact (advance_sound k cmd s u hs).trans (ih u h)

end Feit.TypeA4PairTorusWordReductionR22
