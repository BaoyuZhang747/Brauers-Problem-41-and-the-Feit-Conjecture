import Feit.TrialityTrivialKernelFixedCellsR56
import Feit.CyclicLeviFieldInductionR28

/-! Attach the fixed-cell proof to the literal inflated trivial Levi source
and the field unit built from the SAME prescribed extension Xi. Neither Xi
nor its generator is replaced by the identity. No support presentation or
commutant hypothesis is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityTrivialInflatedCommutantR56
open Representation ParabolicLeviProjectionR13
open CoinducedDoubleCosetDecompositionR16
open CyclicLiftQuotientR14 CyclicLiftSourceTransportR14

variable {S : Type*} [Group S] [Fintype S]
  (phi : MulAut S) (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]
  (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
  (hU : U.map phi.toMonoidHom = U)
local notation "V" => Fin 1 → ℂ
local notation "rho" => Representation.trivial ℂ L V
local notation "Z" => inflate P L U hLP hUP hdis hfactor rho

/-- Inflation of this actual trivial source is literally trivial. -/
theorem inflate_eq_trivial : Z = Representation.trivial ℂ P V := rfl

/-- The original Xi field unit, on the same inflated carrier, commutes with
its full endomorphism space once all actual cells have fixed representatives. -/
theorem field_commutes
    (Xi : Representation ℂ (carrier phi L 1) V)
    (hext : ∀ l : L, Xi (lowerHom phi L 1 l) = rho l)
    (rep : Cell P → S) (hcell : ∀ c, cellOf P (rep c) = c)
    (hfixed : ∀ c, phi (rep c) = rep c)
    (A : IntertwiningMap (coind P.subtype Z) (coind P.subtype Z)) :
    Commute (CyclicLeviFieldInductionR28.fieldUnit phi P L U hLP hUP hdis hfactor
      hP hL hU rho Xi hext).val A.toLinearMap := by
  apply LinearMap.ext
  intro x
  exact TrialityTrivialKernelFixedCellsR56.commutes P phi hP
    (LinearMap.GeneralLinearGroup.toLinearEquiv (sourceUnit phi L 1 Xi))
    rep hcell hfixed A x

end Feit.TrialityTrivialInflatedCommutantR56
