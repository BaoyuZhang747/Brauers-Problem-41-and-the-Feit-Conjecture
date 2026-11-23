import Feit.SourceUniformSupportScalarR6
import Feit.SourceUnequalDualSupportR6

/-! The scalar product over ONLY the larger staircase label of the literal
same-psi unequal source. The selected colour is the original lambda*mu_k
coset, despite the full support having degree mass 2k. Its product is the
original degree-one coset pairing, and normalization gives an exact rational
sign times the primitive source power. No beta value or allocation-functional
identity is assumed or asserted. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalFirstColourScalarR6
open Function BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteTorusDualOrbitsR3 SourceScalarCentralWeightR6 SourceScalarDualOrbitsR5
open SourceScalarDeterminantBridgeR5 OrdinaryUniformRootCosetR6
open FiniteSourceTwoColourTorusR6 StaircaseYoungDiagramsR2
open FiniteDualSupportAdamsR6 SourceUniformScalarValueR6

section Selected
variable (L : Type*) [Field L] (φ : MulAut Lˣ) (m n : ℕ)
  [Finite (fixedTorus φ m)]
local instance : Finite (BoundedOrbits (torusAutomorphism φ m).toEquiv n) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance : Fintype (BoundedOrbits (torusAutomorphism φ m).toEquiv n) :=
  Fintype.ofFinite _

def selectedNorm (μ : YoungDiagram) (lam : ScalarLabels L φ m n) : fixedTorus φ 1 :=
  ∏ o, scalarNorm φ m o.val ^ (if lam.val o=μ then 1 else 0)

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p) [IsAlgClosed L]
  (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQzero : (Q:L)=0)
  (hQ : ∀d:ℕ,0<d → Q^d≠1 ∧ Q^d≠ -1) (hm : 0<m)

theorem selectedWeight_eq_selectedNorm (μ : YoungDiagram) (hμ : μ≠⊥)
    (lam : ScalarLabels L φ m n) (c : fixedTorus φ 1) :
    (∏ o : Support φ m n (labelsEquiv F L p ψ φ Q hφ hQzero m hm n lam),
      FiniteDualScalarExpressionsR6.orbitWeight L φ Q hφ hQ m hm n c o.val ^
        (if (labelsEquiv F L p ψ φ Q hφ hQzero m hm n lam).val o.val=μ then 1 else 0)) =
      (dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos
        (selectedNorm L φ m n μ lam) c : ℂ) := by
  let ld := labelsEquiv F L p ψ φ Q hφ hQzero m hm n lam
  calc
    _ = ∏ o : FiniteTorusDualLabelsR3.BoundedDualOrbits φ m ℂ n,
        FiniteDualScalarExpressionsR6.orbitWeight L φ Q hφ hQ m hm n c o ^
          (if ld.val o=μ then 1 else 0) := by
      apply Fintype.prod_of_injective (fun o : Support φ m n ld => o.val)
        Subtype.val_injective
      · intro o ho
        have hz : ld.val o=⊥ := by
          by_contra hn
          exact ho ⟨⟨o,hn⟩,rfl⟩
        simp only [hz,if_neg hμ.symm,pow_zero]
      · intro o
        rfl
    _ = _ := by
      rw [← Equiv.prod_comp (boundedOrbitEquiv F L p ψ φ Q hφ hQzero m hm n)]
      simp only [ld,labelsEquiv_apply,orbitWeight_eq_scalarNorm]
      rw [dualCharacter_symmetric F L p ψ φ Q hφ hQzero 1 Nat.one_pos]
      simp only [selectedNorm,map_prod,map_pow,Units.coe_prod,Units.val_pow_eq_pow_val]
      apply Finset.prod_congr rfl
      intro o _
      rw [dualCharacter_symmetric F L p ψ φ Q hφ hQzero 1 Nat.one_pos]
end Selected

theorem scalarColour_eq_first {L : Type*} [Field L] (k : ℕ) (lam : Lˣ)
    (a b : ℕ) (ha : 0<a) (hab : a≠b) (x : Lˣ) :
    scalarColour k lam a b x=staircase a ↔ x∈coset k lam := by
  have hba := staircase_ne_of_ne hab.symm
  have hbot := (OrdinaryUniformTorusLabelR6.staircase_ne_bot ha).symm
  unfold scalarColour
  split_ifs <;> simp_all

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b) (hab : a≠b)
  (hstable : Stable φ k lam)
  [Finite (fixedTorus φ (rank k a b).factorial)]
local instance : Fintype (fixedTorus φ (rank k a b).factorial) := Fintype.ofFinite _
local instance : Fintype (coset k lam) := Fintype.ofFinite _
local instance : Fintype (Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv) :=
  Fintype.ofFinite _
local instance : Finite (BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv
    (rank k a b)) := Finite.of_injective Subtype.val Subtype.val_injective
local instance : Fintype (BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv
    (rank k a b)) := Fintype.ofFinite _

include hab in
theorem selectedNorm_val :
    (selectedNorm L φ (rank k a b).factorial (rank k a b) (staircase a)
      (labels φ k lam hstable F p ψ h2kp a b ha hb)).val =
      SourceUniformEigenvalueProductR6.eigenvalueProduct k lam := by
  let d := (rank k a b).factorial
  let emb : BoundedOrbits (torusAutomorphism φ d).toEquiv (rank k a b) ↪
      Orbits (torusAutomorphism φ d).toEquiv := ⟨Subtype.val,Subtype.val_injective⟩
  change (fixedTorus φ 1).subtype
    (∏ o : BoundedOrbits (torusAutomorphism φ d).toEquiv (rank k a b),
      scalarNorm φ d o.val ^
        (if orbitLabel φ k lam hstable a b d o.val=staircase a then 1 else 0)) = _
  rw [map_prod]
  simp only [map_pow,Subgroup.subtype_apply]
  calc
    _ = ∏ o : Orbits (torusAutomorphism φ d).toEquiv,
        (scalarNorm φ d o).val ^
          (if orbitLabel φ k lam hstable a b d o=staircase a then 1 else 0) := by
      apply Fintype.prod_of_injective emb emb.injective
      · intro o ho
        have hz : orbitLabel φ k lam hstable a b d o≠staircase a := by
          intro he
          have hc : (orbitLabel φ k lam hstable a b d o).card≠0 := by
            rw [he]
            exact (OrdinaryUniformTorusLabelR6.staircase_card_pos ha).ne'
          exact ho ⟨⟨o,supported_degree_bounds φ k lam hstable F p ψ h2kp a b ha hb o hc⟩,rfl⟩
        simp only [if_neg hz,pow_zero]
      · intro o
        rfl
    _ = ∏ x : fixedTorus φ d, x.val ^
        (if orbitLabel φ k lam hstable a b d (Quotient.mk _ x)=staircase a then 1 else 0) :=
      SourceUniformCentralWeightR6.prod_norms_eq_points φ d
        (fun o => if orbitLabel φ k lam hstable a b d o=staircase a then 1 else 0)
    _ = ∏ x : fixedTorus φ d, x.val ^ (if x.val∈coset k lam then 1 else 0) := by
      apply Finset.prod_congr rfl
      intro x _
      rw [orbitLabel_mk φ k lam hstable a b d ha,
        scalarColour_eq_first k lam a b ha hab]
    _ = ∏ x : coset k lam, x.val := by
      have hkN : k≤rank k a b := (by omega : k≤2*k).trans (two_k_le_rank k ha hb)
      let e := toTorus φ k lam hstable F p ψ (small_coprime k p h2kp) (rank k a b) hkN
      symm
      apply Fintype.prod_of_injective e
        (toTorus_injective φ k lam hstable F p ψ (small_coprime k p h2kp) (rank k a b) hkN)
      · intro x hx
        have hm : x.val∉coset k lam := by
          intro hm
          exact hx ⟨⟨x.val,hm⟩,Subtype.ext rfl⟩
        simp only [if_neg hm,pow_zero]
      · intro x
        change x.val=x.val^(if x.val∈coset k lam then 1 else 0)
        rw [if_pos x.property,pow_one]
    _ = _ := rfl

include hab in
theorem selectedNorm_one
    [Finite (fixedTorus φ (OrdinaryUniformTorusLabelR6.rank k 1).factorial)] :
    selectedNorm L φ (rank k a b).factorial (rank k a b) (staircase a)
      (labels φ k lam hstable F p ψ h2kp a b ha hb) =
      SourceUniformCentralWeightR6.uniformProduct F L p ψ φ k
        (small_coprime k p h2kp) lam 1 Nat.one_pos hstable := by
  apply Subtype.ext
  rw [selectedNorm_val F L p ψ φ k h2kp lam a b ha hb hab hstable]
  change _=(lam^k*(-1:Lˣ)^(k-1))^(staircase 1).card
  rw [StaircaseDimensionR3.staircase_card_eq]
  simpa using SourceUniformEigenvalueProductR6.eigenvalueProduct_source k F p ψ
    (small_coprime k p h2kp) lam

variable [IsAlgClosed L] (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQzero : (Q:L)=0)
  (hQ : ∀d:ℕ,0<d → Q^d≠1 ∧ Q^d≠ -1)

include hab in
theorem selected_rat_primitive (N : ℕ) [NeZero N] (ε t : ℤ)
    (hε : ε=1 ∨ ε= -1) (hQN : Q-1=ε*(N:ℤ)) (hpar : Even N ∨ Odd k)
    (hnormalized : (ψ lam).val=ScalarRootJoinCongruenceR3.chosenRoot k N ε t)
    (r : ℕ) (hr : 0<r) (c : fixedTorus φ 1) (horder : orderOf c.val=r) :
    ∃ s : ℚ, (s=1 ∨ s= -1) ∧ s≠0 ∧
      (∏ o : Support φ (rank k a b).factorial (rank k a b)
          (SourceUnequalDualSupportR6.dualLabel F L p ψ φ Q hφ hQzero
            k h2kp lam hstable a b ha hb),
        FiniteDualScalarExpressionsR6.orbitWeight L φ Q hφ hQ (rank k a b).factorial
          (Nat.factorial_pos _) (rank k a b) c o.val ^
          (if (SourceUnequalDualSupportR6.dualLabel F L p ψ φ Q hφ hQzero
            k h2kp lam hstable a b ha hb).val o.val=staircase a then 1 else 0)) =
        (s:ℂ)*((ψ c.val).val:ℂ)^t ∧
      IsPrimitiveRoot (((ψ c.val).val:ℂ)^t) (r/Nat.gcd r t.natAbs) := by
  let : Finite (fixedTorus φ (OrdinaryUniformTorusLabelR6.rank k 1).factorial) :=
    finite_fixedTorus F L p ψ φ Q hφ hQzero
      (OrdinaryUniformTorusLabelR6.rank k 1).factorial (Nat.factorial_pos _)
  obtain ⟨s,hs,he,hp⟩ := normalized_pairing_rat_primitive F L p ψ k
    (small_coprime k p h2kp) φ lam hstable Q hφ hQzero N ε t hε hQN hpar
    hnormalized r hr c horder
  refine ⟨s,hs,?_,?_,hp⟩
  · rcases hs with hs|hs <;> simp [hs]
  · rw [SourceUnequalDualSupportR6.dualLabel,
      selectedWeight_eq_selectedNorm L φ (rank k a b).factorial (rank k a b)
        F p ψ Q hφ hQzero hQ (Nat.factorial_pos _) (staircase a)
        (OrdinaryUniformTorusLabelR6.staircase_ne_bot ha),
      selectedNorm_one F L p ψ φ k h2kp lam a b ha hb hab hstable]
    exact he

end Feit.SourceUnequalFirstColourScalarR6
