import Feit.ActualScalarFamilyPointProfilesR6

/-! Direct applicability for the original manuscript family constructors.
The whole weighted stabilizer, its order, actual supported representatives
and one-orbit or graph-fixed two-coset conditions are all derived. The SAME
original lambda/psi and exact source rank are retained. No family comparison,
desired orbit condition or source-character assumption is supplied. -/

noncomputable section
namespace Feit.SourceStaircaseFamilyApplicabilityR6
open FiniteTorusCharacterFourierR3 OrdinaryUniformRootCosetR6 StaircaseYoungDiagramsR2
open ScalarLabelWeightedSupportR6 WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (psi : SourceFiniteFieldConventionR5.Convention L p)
  (phi : MulAut Lˣ) (k : ℕ) [NeZero k] (c : Lˣ)

theorem uniform (hkp : k.Coprime p) (a : ℕ) (ha : 0<a)
    (hstable : Stable phi k c)
    [Finite (fixedTorus phi (OrdinaryUniformTorusLabelR6.rank k a).factorial)] :
    let n := OrdinaryUniformTorusLabelR6.rank k a
    let lam := OrdinaryUniformTorusLabelR6.labels phi k c hstable a F p psi hkp ha
    (∀o,∃b,lam.val o=staircase b) ∧
    stabilizer (weight L phi n.factorial n lam)=rootsOfUnity k L ∧
    Nat.card (stabilizer (weight L phi n.factorial n lam))=k ∧
    c∈support (weight L phi n.factorial n lam) ∧
    (∀x∈support (weight L phi n.factorial n lam),c⁻¹*x∈stabilizer (weight L phi n.factorial n lam)) := by
  dsimp only
  exact ⟨ActualScalarFamilyPointProfilesR6.uniform_staircases F L p psi phi k c hkp a ha hstable,
    ScalarStaircaseFamilyApplicabilityR6.uniform_applicability F p psi phi _ _ _ k hkp c a ha
      (ActualScalarFamilyPointProfilesR6.uniform_full_points F L p psi phi k c hkp a ha hstable)⟩

theorem unequal (h2kp : (2*k).Coprime p) (a b : ℕ) (hb : 0<b) (hba : b<a)
    (hstable : Stable phi k c)
    [Finite (fixedTorus phi (FiniteSourceTwoColourTorusR6.rank k a b).factorial)] :
    let n := FiniteSourceTwoColourTorusR6.rank k a b
    let lam := FiniteSourceTwoColourTorusR6.labels phi k c hstable F p psi h2kp a b (lt_trans hb hba) hb
    (∀o,∃j,lam.val o=staircase j) ∧
    stabilizer (weight L phi n.factorial n lam)=rootsOfUnity k L ∧
    Nat.card (stabilizer (weight L phi n.factorial n lam))=k ∧
    c∈support (weight L phi n.factorial n lam) ∧
    (∃ e : Lˣ,e∈support (weight L phi n.factorial n lam) ∧ c⁻¹*e∉stabilizer (weight L phi n.factorial n lam)) ∧
    (∀x∈support (weight L phi n.factorial n lam),graphFixed (stabilizer (weight L phi n.factorial n lam)) (c^2) x) := by
  dsimp only
  exact ⟨ActualScalarFamilyPointProfilesR6.unequal_staircases F L p psi phi k c h2kp a b (lt_trans hb hba) hb hstable,
    ScalarStaircaseFamilyApplicabilityR6.unequal_applicability F p psi phi _ _ _ k h2kp c a b hb hba
      (ActualScalarFamilyPointProfilesR6.unequal_full_points F L p psi phi k c h2kp a b (lt_trans hb hba) hb hstable)⟩

end Feit.SourceStaircaseFamilyApplicabilityR6
