import Feit.CenteredUnitaryScalarElementR5
import Feit.FiniteFieldPowerIndexR3
import Feit.CenteredUnitaryFiniteCountsR3

/-!
Exact order and coprimality for the literal signed-unitary one-string
scalar.  The actual quadratic norm-one group supplies a unit of order
gcd(k,q+1).  Its order is prime to the characteristic, whereas the actual
U2 image has prime-power order.  No beta value or scalar-label comparison
is assumed.
-/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredUnitaryScalarCoprimeR5
open CenteredJordanSumR2 CenteredUnitaryCayleyR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryScalarElementR5
open CenteredUnitaryNoncentralR3 EmbeddedHeisenbergInductionR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

/-- The actual norm-one group supplies the manuscript scalar order. -/
theorem exists_source_unit (k : ℕ) : ∃ x : normOneUnits F K hquad,
    orderOf x = Nat.gcd k (Nat.card F + 1) ∧ x ^ k = 1 := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := normOneUnits F K hquad)
  let h := Nat.gcd k (Nat.card F + 1)
  have hd : h ∣ orderOf g := by
    rw [hg, FiniteFieldPowerIndexR3.normOneUnits_card]
    exact Nat.gcd_dvd_right _ _
  have hx : orderOf (g ^ (orderOf g / h)) = h :=
    orderOf_pow_orderOf_div (by rw [hg]; exact Nat.card_pos.ne') hd
  refine ⟨g ^ (orderOf g / h), hx, ?_⟩
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [hx]
  exact Nat.gcd_dvd_left _ _

variable {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)

theorem scalarHom_injective (hs₀ : 0 < lengths s₀) :
    Function.Injective (scalarHom F K hquad lengths s₀) := by
  intro x y he
  apply Subtype.ext
  apply Units.ext
  have h := congrArg (fun g : (SourceMatrix K lengths)ˣ =>
    g.val ⟨s₀, ⟨0, hs₀⟩⟩ ⟨s₀, ⟨0, hs₀⟩⟩) he
  simpa using h

theorem special_order (hp : ∀ s, 0 < lengths s)
    (x : normOneUnits F K hquad) (hx : x ^ lengths s₀ = 1) :
    orderOf (special F K hquad lengths s₀ hp x hx) = orderOf x := by
  rw [← orderOf_injective (specialUnitarySubgroup F K hquad lengths).subtype
    Subtype.val_injective]
  change orderOf (scalarHom F K hquad lengths s₀ x) = orderOf x
  exact orderOf_injective (scalarHom F K hquad lengths s₀)
    (scalarHom_injective F K hquad lengths s₀ (hp s₀)) x

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem unit_order_coprime (x : normOneUnits F K hquad) : p.Coprime (orderOf x) := by
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  let : Fintype F := Fintype.ofFinite F
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  obtain ⟨f, _, hf⟩ := FiniteField.card F p
  have hcard : Nat.card F = p ^ (f : ℕ) := by
    simpa only [Nat.card_eq_fintype_card] using hf
  have hpdiv : p ∣ Nat.card F := by
    rw [hcard]
    exact dvd_pow_self p f.ne_zero
  have hcop : p.Coprime (Nat.card F + 1) :=
    (Nat.coprime_add_iff_right hpdiv).mpr (by simp)
  apply Nat.Coprime.of_dvd_right (orderOf_dvd_natCard x)
  simpa only [FiniteFieldPowerIndexR3.normOneUnits_card] using hcop

theorem normalImage_isPGroup : IsPGroup p (normalImage F K hquad lengths) := by
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hn := CenteredUnitaryFiltrationR2.isPGroup_nextSubgroup F K hquad lengths p 1 zero_lt_one
  exact hn.of_equiv (ambientEquiv (inclusion F K hquad lengths)
    (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
    (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths))

include p in
theorem normalImage_order_coprime (hp : ∀ s, 0 < lengths s)
    (x : normOneUnits F K hquad) (hx : x ^ lengths s₀ = 1) :
    (Nat.card (normalImage F K hquad lengths)).Coprime
      (orderOf (special F K hquad lengths s₀ hp x hx)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  obtain ⟨e, he⟩ := (normalImage_isPGroup F K hquad lengths p).exists_card_eq
  rw [he, special_order F K hquad lengths s₀ hp x hx]
  exact (unit_order_coprime F K hquad p x).pow_left e

end Feit.CenteredUnitaryScalarCoprimeR5
