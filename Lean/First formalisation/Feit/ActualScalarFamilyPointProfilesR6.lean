import Feit.ScalarStaircaseFamilyApplicabilityR6
import Feit.OrdinaryUniformActualLabelsR6
import Feit.SourcePacketTwoColourR6

/-! Recover the literal manuscript profiles from the actual constructed labels,
including zero extension outside the factorial torus. Combined with the exact
full weighted stabilizer computation, these discharge the source-family
applicability conditions without changing lambda, psi, rank or conductor. -/

noncomputable section
open scoped Classical
namespace Feit.ActualScalarFamilyPointProfilesR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 OrdinaryUniformRootCosetR6 StaircaseYoungDiagramsR2
open BoundedPermutationOrbitsR3 BoundedOrbitFixedPointSumR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (psi : SourceFiniteFieldConventionR5.Convention L p)
  (phi : MulAut Lˣ) (k : ℕ) [NeZero k] (c : Lˣ)

theorem uniform_full_points (hkp : k.Coprime p) (a : ℕ) (ha : 0<a)
    (hstable : Stable phi k c)
    [Finite (fixedTorus phi (OrdinaryUniformTorusLabelR6.rank k a).factorial)] :
    pointLabel L phi _ _ (OrdinaryUniformTorusLabelR6.labels phi k c hstable a F p psi hkp ha)=
      (fun x => if x∈coset k c then staircase a else ⊥) := by
  funext x
  by_cases hx : x∈fixedTorus phi (OrdinaryUniformTorusLabelR6.rank k a).factorial
  · let y : fixedTorus phi (OrdinaryUniformTorusLabelR6.rank k a).factorial := ⟨x,hx⟩
    rw [show x=y.val from rfl,pointLabel_apply]
    unfold FinitePointPartitionLabelsR6.points FinitePointPartitionLabelsR6.extend
    split
    · rename_i hbound
      exact OrdinaryUniformTorusLabelR6.labels_apply phi k c hstable a F p psi hkp ha
        ⟨Quotient.mk _ y,hbound⟩ y rfl
    · rename_i hbound
      have hz : (OrdinaryUniformTorusLabelR6.orbitLabel phi k c hstable a
          (OrdinaryUniformTorusLabelR6.rank k a).factorial (Quotient.mk _ y)).card=0 := by
        by_contra hn
        exact hbound (OrdinaryUniformTorusLabelR6.supported_degree_bounds phi k c hstable a
          (OrdinaryUniformTorusLabelR6.rank k a).factorial F p psi hkp ha (Quotient.mk _ y) hn)
      simpa only [OrdinaryUniformTorusLabelR6.orbitLabel_mk] using
        ((MatrixPrimarySupportR3.diagram_card_eq_zero _).mp hz).symm
  · have hn : x∉coset k c := by
      intro hm
      exact hx (OrdinaryUniformTorusLabelR6.supportPoint phi k c hstable a F p psi hkp ha ⟨x,hm⟩).val.property
    rw [pointLabel_outside _ _ _ _ _ x hx,if_neg hn]

theorem unequal_full_points (h2kp : (2*k).Coprime p) (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hstable : Stable phi k c)
    [Finite (fixedTorus phi (FiniteSourceTwoColourTorusR6.rank k a b).factorial)] :
    pointLabel L phi _ _ (FiniteSourceTwoColourTorusR6.labels phi k c hstable F p psi h2kp a b ha hb)=
      FiniteSourceTwoColourTorusR6.scalarColour k c a b := by
  funext x
  by_cases hx : x∈fixedTorus phi (FiniteSourceTwoColourTorusR6.rank k a b).factorial
  · let y : fixedTorus phi (FiniteSourceTwoColourTorusR6.rank k a b).factorial := ⟨x,hx⟩
    rw [show x=y.val from rfl,pointLabel_apply]
    unfold FinitePointPartitionLabelsR6.points FinitePointPartitionLabelsR6.extend
    split
    · rename_i hbound
      exact FiniteSourceTwoColourTorusR6.labels_apply phi k c hstable F p psi h2kp a b ha hb
        ⟨Quotient.mk _ y,hbound⟩ y rfl
    · rename_i hbound
      have hz : (FiniteSourceTwoColourTorusR6.orbitLabel phi k c hstable a b
          (FiniteSourceTwoColourTorusR6.rank k a b).factorial (Quotient.mk _ y)).card=0 := by
        by_contra hn
        exact hbound (FiniteSourceTwoColourTorusR6.supported_degree_bounds phi k c hstable
          F p psi h2kp a b ha hb (Quotient.mk _ y) hn)
      simpa only [FiniteSourceTwoColourTorusR6.orbitLabel_mk phi k c hstable a b _ ha] using
        ((MatrixPrimarySupportR3.diagram_card_eq_zero _).mp hz).symm
  · have hn : x∉coset (2*k) c := by
      intro hm
      exact hx (FiniteSourceTwoColourTorusR6.supportPoint phi k c hstable F p psi h2kp a b ha hb ⟨x,hm⟩).val.property
    have hn' : x∉coset k c := fun hm => hn (FiniteSourceTwoColourTorusR6.small_subset_large k c hm)
    rw [pointLabel_outside _ _ _ _ _ x hx]
    simp only [FiniteSourceTwoColourTorusR6.scalarColour,if_neg hn,if_neg hn']

theorem uniform_staircases (hkp : k.Coprime p) (a : ℕ) (ha : 0<a)
    (hstable : Stable phi k c)
    [Finite (fixedTorus phi (OrdinaryUniformTorusLabelR6.rank k a).factorial)] :
    ∀o,∃b,(OrdinaryUniformTorusLabelR6.labels phi k c hstable a F p psi hkp ha).val o=staircase b := by
  intro o
  rw [← pointLabel_orbit L phi _ _ _ o,
    congrFun (uniform_full_points F L p psi phi k c hkp a ha hstable) o.val.out.val]
  split
  · exact ⟨a,rfl⟩
  · refine ⟨0,?_⟩
    apply YoungDiagram.ext
    simp [staircase]

theorem unequal_staircases (h2kp : (2*k).Coprime p) (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hstable : Stable phi k c)
    [Finite (fixedTorus phi (FiniteSourceTwoColourTorusR6.rank k a b).factorial)] :
    ∀o,∃j,(FiniteSourceTwoColourTorusR6.labels phi k c hstable F p psi h2kp a b ha hb).val o=staircase j := by
  intro o
  rw [← pointLabel_orbit L phi _ _ _ o,
    congrFun (unequal_full_points F L p psi phi k c h2kp a b ha hb hstable) o.val.out.val]
  unfold FiniteSourceTwoColourTorusR6.scalarColour
  split
  · exact ⟨a,rfl⟩
  · split
    · exact ⟨b,rfl⟩
    · refine ⟨0,?_⟩
      apply YoungDiagram.ext
      simp [staircase]

end Feit.ActualScalarFamilyPointProfilesR6
