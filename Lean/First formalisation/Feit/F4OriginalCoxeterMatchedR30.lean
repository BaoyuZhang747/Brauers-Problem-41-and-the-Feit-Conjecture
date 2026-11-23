import Feit.F4OriginalCoxeterUpperR30
import Feit.F4OriginalCoxeterLowerR30
import Feit.F4CoxeterMatchedPairR30

/-! The seven original Coxeter rows on their literal cyclic ambient.
The root, upper extension, faithful lower line and Lang witnesses are chosen
internally before all coefficient actions. The two exchanged B2 characters
are a separate Harish-Chandra argument and are not included here. -/
noncomputable section
namespace Feit.F4OriginalCoxeterMatchedR30
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open F4OriginalCoxeterUpperR30 F4OriginalCoxeterLowerR30
open F4CoxeterCyclicLowerR30 F4CoxeterCoefficientRowsR30

def Conclusion {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
    [Finite (fixed sigma (2 * f))] (chi : Irr (fixed sigma (2 * f))) : Prop :=
  (∀ e : Subgroup.zpowers (automorphism sigma (2 * f) hr),
    ∀ g : fixed sigma (2 * f), chi (e.val g) = chi g) ∧
  ∃ H : Subgroup (Ambient (automorphism sigma (2 * f) hr)),
    Nonempty (CyclotomicMatchedPairData (normal (automorphism sigma (2 * f) hr)) H
      (chi.realization.pullbackOfEquiv (normalEquiv (automorphism sigma (2 * f) hr)).symm)
      (conjugationImage (normal (automorphism sigma (2 * f) hr))))

theorem exceptional_stabilizer {X : Type*} [Group X] (sigma : X →* X)
    (f : ℕ) (hr : 0 < 2 * f) [Finite (fixed sigma (2 * f))]
    (chi : Irr (fixed sigma (2 * f))) (h : Conclusion sigma f hr chi) :
    {e : Subgroup.zpowers (automorphism sigma (2 * f) hr) |
      ∀ g : fixed sigma (2 * f), chi (e.val g) = chi g} = Set.univ := by
  apply Set.eq_univ_of_forall
  exact h.1

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

universe u
variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
  (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
  (f : ℕ) (hr : 0 < 2 * f) [Fintype (fixed (pointEnd L sigma) (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition (pointEnd L sigma) f hr)
  {Borels : Type*} (D : G2CoxeterOriginalGalleryR29.Geometry (B := Borels) (pointEnd L sigma) f hr)

include hLang hDomain A in
theorem exists_original_matched
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K) (xi r : Kˣ)
    (m : ℕ) (hm : 1 < m) (hKm : K = cyclotomicField m)
    (z : fixed (pointEnd L sigma) 1) (hz : orderOf z = m)
    (hxi : (((xi : K) : ℂ) ^ m) = 1)
    (chi : Irr (fixed (pointEnd L sigma) (2 * f))) (hchi : chi.field ≤ K)
    (U : UniformCohomologyInput.{u} D K hK hI xi r chi)
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBN : BrauerRealisationInput (normal (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBQ : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr) ⧸
      normal (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)),
      BrauerRealisationInput H) :
    Conclusion (pointEnd L sigma) f hr chi := by
  obtain ⟨alpha, halpha, hinv, Z, hZn, hreturns⟩ := exists_upper_of_phase_power
    D K hK xi chi hI r m (by omega) hxi A.order hchi U hBA hBN hBQ
  let L0 := F4OriginalFixedEightR30.lower (pointEnd L sigma) z
  let hL0 := F4OriginalFixedEightR30.lower_fixed (pointEnd L sigma) z
  letI := originalFinite (pointEnd L sigma) z m hz (by omega)
  have hcard : Nat.card L0 = m := original_card (pointEnd L sigma) z m hz
  obtain ⟨lambda, hb, _, n, _, a, ha, Y, hY, hYalpha, _, _, _⟩ :=
    exists_original_lower F L G sigma hLang hDomain f hr A m hm z hz
      ((xi : K) : ℂ) hxi alpha halpha
  let H := carrier (pointEnd L sigma) f hr L0 hL0 n a ha
  refine ⟨hinv, H, ?_⟩
  apply F4CoxeterMatchedPairR30.matched_of_same_upper
    (pointEnd L sigma) f hr L0 hL0 n a ha A chi Z hZn lambda hb alpha Y hY hYalpha
    (by rw [hcard]; omega) hBA (hBH H)
  intro tau hfix
  have hfixK : FixesFieldInCyclotomicClosure K tau := by
    rw [hKm, ← hcard]
    exact hfix
  let t : (IntermediateField.restrict hK).fixingSubgroup :=
    ⟨tau, (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
      ((fixesFieldInCyclotomicClosure_iff hK tau).mp hfixK)⟩
  exact hreturns hBA t

include hLang hDomain A in
theorem nonreal_matched
    (xi : (cyclotomicField 12)ˣ) (hxi : NonrealPhase xi)
    (z : fixed (pointEnd L sigma) 1) (hz : orderOf z = 12)
    (chi : Irr (fixed (pointEnd L sigma) (2 * f)))
    (hchi : chi.field ≤ cyclotomicField 12)
    (U : UniformCohomologyInput.{u} D (cyclotomicField 12)
      (cyclotomicField_le_closure (by decide)) twelfth_I_mem xi twelfthFactor chi)
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBN : BrauerRealisationInput (normal (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBQ : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr) ⧸
      normal (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)),
      BrauerRealisationInput H) :
    Conclusion (pointEnd L sigma) f hr chi := by
  exact exists_original_matched F L G sigma hLang hDomain f hr A D
    (cyclotomicField 12) (cyclotomicField_le_closure (by decide)) twelfth_I_mem
    xi twelfthFactor 12 (by decide) rfl z hz (nonreal_phase_pow xi hxi)
    chi hchi U hBA hBN hBQ hBH

include hLang hDomain A in
theorem b2_matched (j : Fin 3)
    (z : fixed (pointEnd L sigma) 1) (hz : orderOf z = 8)
    (chi : Irr (fixed (pointEnd L sigma) (2 * f))) (hchi : chi.field = ⊥)
    (U : UniformCohomologyInput.{u} D (cyclotomicField 8)
      (cyclotomicField_le_closure (by decide)) eighth_I_mem (-1)
      (eighthRoot ^ (j.val + 1)) chi)
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBN : BrauerRealisationInput (normal (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBQ : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr) ⧸
      normal (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)),
      BrauerRealisationInput H) :
    Conclusion (pointEnd L sigma) f hr chi := by
  apply exists_original_matched F L G sigma hLang hDomain f hr A D
    (cyclotomicField 8) (cyclotomicField_le_closure (by decide)) eighth_I_mem
    (-1) (eighthRoot ^ (j.val + 1)) 8 (by decide) rfl z hz (by norm_num) chi
  · rw [hchi]
    exact bot_le
  · exact U
  · exact hBA
  · exact hBN
  · exact hBQ
  · exact hBH

end Feit.F4OriginalCoxeterMatchedR30
