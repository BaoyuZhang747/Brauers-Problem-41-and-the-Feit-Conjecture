import Feit.ActualScalarSourceFamilyIdentificationR6
import Feit.ActualScalarUnequalGuardsR6

/-! Reconstruct the actual source families at the original rank. The rank,
prime-to-characteristic order and stable coset are derived from the original
finite-torus label. Equality is transported across that same rank equality;
no character comparison or geometric semisimple interpretation is assumed.
Source: typea_assembly.tex 22--37 and 39--63. -/

noncomputable section
open scoped Classical
namespace Feit.ActualScalarFamilyRankReconstructionR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (phi : MulAut Lˣ)

theorem uniform_cast (n k : ℕ) [NeZero k] (c : Lˣ)
    (hkp : k.Coprime p) (a : ℕ) (ha : 0<a) (hstable : Stable phi k c)
    (hrank : n=OrdinaryUniformTorusLabelR6.rank k a)
    [Finite (fixedTorus phi n.factorial)]
    [Finite (fixedTorus phi (OrdinaryUniformTorusLabelR6.rank k a).factorial)]
    (lam : ScalarLabels L phi n.factorial n)
    (hlabel : pointLabel L phi n.factorial n lam=
      fun x => if x ∈ coset k c then staircase a else ⊥) :
    HEq lam (OrdinaryUniformTorusLabelR6.labels phi k c hstable a F p psi hkp ha) := by
  subst n
  exact heq_of_eq (ActualScalarSourceFamilyIdentificationR6.uniform_labels
    F L p psi phi k c hkp a ha hstable lam hlabel)

theorem unequal_cast (n k : ℕ) [NeZero k] (c : Lˣ)
    (h2kp : (2*k).Coprime p) (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hstable : Stable phi k c) (hrank : n=FiniteSourceTwoColourTorusR6.rank k a b)
    [Finite (fixedTorus phi n.factorial)]
    [Finite (fixedTorus phi (FiniteSourceTwoColourTorusR6.rank k a b).factorial)]
    (lam : ScalarLabels L phi n.factorial n)
    (hlabel : pointLabel L phi n.factorial n lam=
      FiniteSourceTwoColourTorusR6.scalarColour k c a b) :
    HEq lam (FiniteSourceTwoColourTorusR6.labels phi k c hstable F p psi h2kp a b ha hb) := by
  subst n
  exact heq_of_eq (ActualScalarSourceFamilyIdentificationR6.unequal_labels
    F L p psi phi k c h2kp a b ha hb hstable lam hlabel)

variable (n : ℕ) [Finite (fixedTorus phi n.factorial)]
local instance torusFintype : Fintype (fixedTorus phi n.factorial) := Fintype.ofFinite _

theorem uniform_reconstruction (lam : ScalarLabels L phi n.factorial n) (hn : 0<n)
    (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
    (c : Lˣ) (hc : c ∈ support (weight L phi n.factorial n lam))
    (horbit : ∀ x ∈ support (weight L phi n.factorial n lam),
      c⁻¹*x ∈ stabilizer (weight L phi n.factorial n lam)) :
    let k := Nat.card (stabilizer (weight L phi n.factorial n lam))
    letI : NeZero k := ⟨(stabilizer_order_pos L phi n.factorial n lam hn).ne'⟩
    ∃ (a : ℕ) (ha : 0<a) (hkp : k.Coprime p) (hstable : Stable phi k c)
      (hrank : n=OrdinaryUniformTorusLabelR6.rank k a),
      letI : Finite (fixedTorus phi (OrdinaryUniformTorusLabelR6.rank k a).factorial) :=
        by rw [← hrank]; infer_instance
      HEq lam (OrdinaryUniformTorusLabelR6.labels phi k c hstable a F p psi hkp ha) := by
  dsimp only
  letI : NeZero (Nat.card (stabilizer (weight L phi n.factorial n lam))) :=
    ⟨(stabilizer_order_pos L phi n.factorial n lam hn).ne'⟩
  obtain ⟨a,ha,hlabel,hstable,hrank⟩ :=
    ActualScalarStaircaseClassificationR6.uniform_classification
      L phi n.factorial n lam hn hstairs c hc horbit
  have hr : n=OrdinaryUniformTorusLabelR6.rank
      (Nat.card (stabilizer (weight L phi n.factorial n lam))) a := by
    simpa only [OrdinaryUniformTorusLabelR6.rank_eq] using hrank
  have hkp := stabilizer_order_coprime L phi n.factorial n lam hn p
  refine ⟨a,ha,hkp,hstable,hr,?_⟩
  letI : Finite (fixedTorus phi (OrdinaryUniformTorusLabelR6.rank (Nat.card (stabilizer (weight L phi n.factorial n lam))) a).factorial) := by rw [← hr]; infer_instance
  exact uniform_cast F L p psi phi n _ c hkp a ha hstable hr lam hlabel

theorem unequal_reconstruction (lam : ScalarLabels L phi n.factorial n) (hn : 0<n)
    (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
    (z c e : Lˣ) (hc : c ∈ support (weight L phi n.factorial n lam))
    (he : e ∈ support (weight L phi n.factorial n lam))
    (hne : c⁻¹*e ∉ stabilizer (weight L phi n.factorial n lam))
    (hgraph : ∀ x ∈ support (weight L phi n.factorial n lam),
      graphFixed (stabilizer (weight L phi n.factorial n lam)) z x) :
    let k := Nat.card (stabilizer (weight L phi n.factorial n lam))
    letI : NeZero k := ⟨(stabilizer_order_pos L phi n.factorial n lam hn).ne'⟩
    ∃ (c' : Lˣ) (a b : ℕ) (hb : 0<b) (hba : b<a)
      (h2kp : (2*k).Coprime p) (hstable : Stable phi k c')
      (hrank : n=FiniteSourceTwoColourTorusR6.rank k a b),
      letI : Finite (fixedTorus phi (FiniteSourceTwoColourTorusR6.rank k a b).factorial) :=
        by rw [← hrank]; infer_instance
      HEq lam (FiniteSourceTwoColourTorusR6.labels phi k c' hstable F p psi h2kp a b
          (lt_trans hb hba) hb) := by
  dsimp only
  letI : NeZero (Nat.card (stabilizer (weight L phi n.factorial n lam))) :=
    ⟨(stabilizer_order_pos L phi n.factorial n lam hn).ne'⟩
  obtain ⟨c',a,b,hb,hba,hlabel,hstable,hrank⟩ :=
    ActualScalarStaircaseClassificationR6.unequal_classification
      L phi n.factorial n lam hn hstairs z c e hc he hne hgraph
  have hr : n=FiniteSourceTwoColourTorusR6.rank
      (Nat.card (stabilizer (weight L phi n.factorial n lam))) a b := by
    simpa only [FiniteSourceTwoColourTorusR6.rank_eq] using hrank
  have h2kp := ActualScalarUnequalGuardsR6.two_order_coprime
    L phi n.factorial n lam hn z c e hc he hne hgraph p
  refine ⟨c',a,b,hb,hba,h2kp,hstable,hr,?_⟩
  letI : Finite (fixedTorus phi (FiniteSourceTwoColourTorusR6.rank (Nat.card (stabilizer (weight L phi n.factorial n lam))) a b).factorial) := by rw [← hr]; infer_instance
  exact unequal_cast F L p psi phi n _ c' h2kp a b (lt_trans hb hba) hb
    hstable hr lam hlabel

end Feit.ActualScalarFamilyRankReconstructionR6
