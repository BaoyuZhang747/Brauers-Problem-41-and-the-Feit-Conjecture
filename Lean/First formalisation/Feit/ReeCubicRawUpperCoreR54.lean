import Feit.ReeCuspidalOddGlobalR37
import Feit.ReeCubicPhaseR37
import Feit.ReeCubicGeneratorTransportR37
import Feit.OrdinaryFieldMatchedPairR33
import Feit.FiniteModelLangGeneralWitnessR11
import Feit.G2OriginalIsolatedOddR29

/-! New reusable phase-choice and abstract raw-upper core extracted from
the still-failed original Ree caller. Exact mathematical declarations,
namespaces and proof bodies are unchanged. This module does not specialize
the actual fixed group or assert the whole original relation. Its first
native pass and focused audit are mandatory; absence of errors in a failed
donor module was never treated as prior acceptance. -/
noncomputable section
set_option Elab.async false
namespace Feit.ReeCubicOriginalSourceR54
open NumberField IsDedekindDomain
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

abbrev K3 := cyclotomicField 3
def hK3 : K3 ≤ cyclotomicClosure := cyclotomicField_le_closure (by decide)

def omega (zeta : K3ˣ) (e : ℕ) : K3ˣ := -1 * zeta ^ e

/-- The source's literal negative cubic scalar has order six. -/
theorem omega_primitive (zeta : K3ˣ) (hzeta : IsPrimitiveRoot zeta 3)
    (e : ℕ) (he : e = 1 ∨ e = 2) : IsPrimitiveRoot (omega zeta e) 6 := by
  have hc : Nat.Coprime e 3 := by rcases he with rfl | rfl <;> decide
  have hp := hzeta.pow_of_coprime e hc
  have hn : IsPrimitiveRoot (-1 : K3ˣ) 2 :=
    IsPrimitiveRoot.coe_units_iff.mp (IsPrimitiveRoot.neg_one (R := K3) 0 (by decide))
  have ho : orderOf (omega zeta e) = 6 := by
    unfold omega
    rw [(Commute.all (-1 : K3ˣ) (zeta ^ e)).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← hn.eq_orderOf, ← hp.eq_orderOf]; decide)]
    rw [← hn.eq_orderOf, ← hp.eq_orderOf]
  simpa only [ho] using IsPrimitiveRoot.orderOf (omega zeta e)

def omegaClosure (zeta : K3ˣ) (e : ℕ) : cyclotomicClosureˣ :=
  Units.map (IntermediateField.inclusion hK3).toMonoidHom (omega zeta e)

theorem omegaClosure_primitive (zeta : K3ˣ) (hzeta : IsPrimitiveRoot zeta 3)
    (e : ℕ) (he : e = 1 ∨ e = 2) : IsPrimitiveRoot (omegaClosure zeta e) 6 :=
  (omega_primitive zeta hzeta e he).map_of_injective
    (Units.map_injective (IntermediateField.inclusion hK3).injective)

/-- This root is chosen before any model or upper extension. -/
def alpha (r : ℕ) (hr : 0 < r) (zeta : K3ˣ) (hzeta : IsPrimitiveRoot zeta 3)
    (e : ℕ) (he : e = 1 ∨ e = 2) : cyclotomicClosureˣ :=
  Classical.choose (ReeCubicPhaseR37.compatible_six_root r hr (omegaClosure zeta e)
    (omegaClosure_primitive zeta hzeta e he))

theorem alpha_spec (r : ℕ) (hr : 0 < r) (zeta : K3ˣ) (hzeta : IsPrimitiveRoot zeta 3)
    (e : ℕ) (he : e = 1 ∨ e = 2) :
    IsPrimitiveRoot (alpha r hr zeta hzeta e he) (6 * r) ∧
      alpha r hr zeta hzeta e he ^ r = omegaClosure zeta e :=
  Classical.choose_spec (ReeCubicPhaseR37.compatible_six_root r hr (omegaClosure zeta e)
    (omegaClosure_primitive zeta hzeta e he))

namespace Internal.GenericUpper

variable {T : Type} [Group T] [Fintype T]
  (phi0 : MulAut T) (K0 : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K0]
  (hK0 : K0 ≤ cyclotomicClosure) (odd0 : Odd (orderOf phi0))
  (phase : cyclotomicClosureˣ) (chi0 : Irr T) (hchi0 : chi0.field ≤ K0)
  (hinv0 : ∀ t, chi0 (phi0 t) = chi0 t)
  (r0 : ℕ) (horder0 : orderOf phi0 = r0) (xi0 : K0ˣ)
  (hphase0 : (((phase : cyclotomicClosure) : ℂ) ^ r0) = ((xi0 : K0) : ℂ))

local notation "gFA" => ReeCuspidalOddGlobalR37.finiteAmbient phi0 K0 hK0 odd0 phase
local notation "gE" => ReeCuspidalOddGlobalR37.coefficientField phi0 K0 hK0 odd0 phase
local notation "gBase" => ReeCuspidalOddGlobalR37.baseField phi0 K0 hK0 odd0 phase
local notation "gPlaces" => ReeCuspidalOddGlobalR37.Places phi0 K0 hK0 odd0 phase
local notation "giK" => ReeCuspidalOddGlobalR37.localBaseEmbedding phi0 K0 hK0 odd0 phase
local notation "gHL" => CyclicLiftQuotientR14.carrier phi0 (⊤ : Subgroup T) 1

include hinv0 horder0 hphase0 in
/-- The retained raw upper caller composed before any scheme or fixed-point
type is substituted. Only its fixing-subgroup interface is converted. -/
theorem raw_upper_returns
    (q0 : K0ˣ) (hq0 : (q0 : K0) = (2 : K0) ^ r0)
    (models : ReeCuspidalOddGlobalR37.Models phi0 K0 hK0 odd0 phase)
    (D : ∀ v : gPlaces, ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion gBase) T phi0 r0
        (Units.map (giK v).toMonoidHom xi0)
        (Units.map (giK v).toMonoidHom q0)
        (CuspidalWholeCarrierLocalR33.localValues K0 (giK v) chi0 hchi0))
    (hcompare : ∀ (v : gPlaces), ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : gE, j (IntermediateField.inclusion (gFA).toAmbient.field_le_closure x) =
        (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input gHL (models v).closure j)
    (hBrauer : ∀ (U : Type) [Group U] [Finite U], BrauerRealisationInput U) :
    ∃ Z : Irr (Ambient phi0), (∀ t, Z (SemidirectProduct.inl t) = chi0 t) ∧
      ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K0 tau →
      ∃ line : Ambient phi0 ⧸ normal phi0 →* ℂˣ,
        Irr.galoisConjugate (hBrauer _) tau Z =
          Z.twist (line.comp (QuotientGroup.mk' (normal phi0))) ∧
        (line (generator phi0) : ℂ) =
          ((tau (phase : cyclotomicClosure) / phase : cyclotomicClosure) : ℂ) := by
  obtain ⟨Z, hZ, hreturns⟩ := ReeCuspidalOddGlobalR37.exists_returns
    phi0 K0 hK0 odd0 phase chi0 hchi0 hinv0 r0 horder0 2 Nat.prime_two
    xi0 xi0 q0 0 (by simp) hq0 hphase0 models
    (hBrauer _) (hBrauer _) (hBrauer _)
    (by letI := CyclicLiftQuotientR14.lowerNormal phi0 (⊤ : Subgroup T) 1
          (CuspidalWholeCarrierLocalR33.top_stable phi0) (Subgroup.one_mem _)
        exact hBrauer _) D hcompare
  refine ⟨Z, hZ, ?_⟩
  intro tau htau
  exact hreturns ⟨tau, (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
    ((fixesFieldInCyclotomicClosure_iff hK0 tau).mp htau)⟩

end Internal.GenericUpper

end Feit.ReeCubicOriginalSourceR54
