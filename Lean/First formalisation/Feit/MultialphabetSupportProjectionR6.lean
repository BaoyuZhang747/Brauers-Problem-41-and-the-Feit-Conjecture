import Feit.MultialphabetNormalizedBaseChangeR3

/-! Literal deletion of inactive scalar alphabets, and its exact effect on
the constructed normalized Hall--Littlewood coordinates. The polynomial map
is rename after killCompl; the coordinate support law is derived from actual
monomial degrees and the existing product basis, not assumed as an input. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.MultialphabetSupportProjectionR6
open MvPolynomial MultialphabetExponentCoordinatesR3
open MultialphabetSymmetricCoordinatesR3 MultialphabetHallLittlewoodBasisR3

variable {O : Type*} [Fintype O] [DecidableEq O]
  (R : Type*) [CommRing R] (w : O → ℕ) (n N : ℕ)

def selectedVariable (A : Finset O) : ({o : O // o ∈ A} × Fin n) → O × Fin n :=
  fun x => (x.1.val, x.2)

theorem selectedVariable_injective (A : Finset O) :
    Function.Injective (selectedVariable n A) := by
  rintro ⟨o, i⟩ ⟨p, j⟩ h
  have ho : o = p := Subtype.ext (congrArg Prod.fst h)
  have hij : i = j := congrArg Prod.snd h
  exact Prod.ext ho hij

theorem mem_selectedVariable_range (A : Finset O) (o : O) (j : Fin n) :
    (o, j) ∈ Set.range (selectedVariable n A) ↔ o ∈ A := by
  constructor
  · rintro ⟨⟨i, k⟩, h⟩
    have he : i.val = o := congrArg Prod.fst h
    exact he ▸ i.property
  · intro h
    exact ⟨(⟨o, h⟩, j), rfl⟩

def keepVariables (A : Finset O) :
    MvPolynomial (O × Fin n) R →ₐ[R] MvPolynomial (O × Fin n) R :=
  (rename (selectedVariable n A)).comp (killCompl (selectedVariable_injective n A))

def supportedPattern (A : Finset O) (k : Patterns w N) : Prop :=
  ∀ o, o ∉ A → (k.val o).val = 0

theorem flatten_supported (A : Finset O) (a : ExponentData w n N) :
    (↑(flatten w n N a).val.support : Set (O × Fin n)) ⊆
      Set.range (selectedVariable n A) ↔ supportedPattern w N A a.1 := by
  constructor
  · intro hs o ho
    have hz : (a.2 o).val = 0 := by
      ext j
      by_contra h
      have hm : (o,j) ∈ (flatten w n N a).val.support := by
        rw [Finsupp.mem_support_iff, flatten_apply]
        exact h
      exact ho ((mem_selectedVariable_range n A o j).mp (hs hm))
    calc
      (a.1.val o).val = (a.2 o).val.degree := (a.2 o).property.symm
      _ = 0 := by rw [hz]; simp
  · intro hs x hx
    rcases x with ⟨o,j⟩
    apply (mem_selectedVariable_range n A o j).mpr
    by_contra ho
    have hz : (a.2 o).val = 0 :=
      (Finsupp.degree_eq_zero_iff _).mp ((a.2 o).property.trans (hs o ho))
    have hn := Finsupp.mem_support_iff.mp hx
    rw [flatten_apply, hz] at hn
    exact hn rfl

theorem keepVariables_monomial (A : Finset O) (a : ExponentData w n N) (c : R) :
    keepVariables R n A (monomial (flatten w n N a).val c) =
      if supportedPattern w N A a.1 then monomial (flatten w n N a).val c else 0 := by
  change rename (selectedVariable n A)
    (killCompl (selectedVariable_injective n A) (monomial (flatten w n N a).val c)) = _
  rw [killCompl_monomial]
  by_cases hs : supportedPattern w N A a.1
  · rw [if_pos ((flatten_supported w n N A a).mpr hs), if_pos hs, rename_monomial,
      Finsupp.mapDomain_comapDomain _ (selectedVariable_injective n A)
        (flatten w n N a).val ((flatten_supported w n N A a).mpr hs)]
  · rw [if_neg (fun h => hs ((flatten_supported w n N A a).mp h)), if_neg hs, map_zero]

def keepVector (A : Finset O) (p : space R w n N) : space R w n N :=
  reconstructionVector R w n N (fun k q =>
    if supportedPattern w N A k then coordinateMap R w n N p k q else 0)

theorem coordinates_keepVector (A : Finset O) (p : space R w n N) :
    coordinateMap R w n N (keepVector R w n N A p) =
      fun k q => if supportedPattern w N A k then coordinateMap R w n N p k q else 0 :=
  coordinates_reconstruction R w n N _

theorem reconstruction_coordinates (hw : ∀ o, 0 < w o) (p : space R w n N) :
    reconstructionVector R w n N (coordinateMap R w n N p) = p := by
  apply coordinateMap_injective R w n N hw
  exact coordinates_reconstruction R w n N _

theorem keepVector_val (hw : ∀ o, 0 < w o) (A : Finset O) (p : space R w n N) :
    (keepVector R w n N A p).val = keepVariables R n A p.val := by
  have hp := congrArg Subtype.val (reconstruction_coordinates R w n N hw p)
  change reconstruct R w n N (coordinateMap R w n N p) = p.val at hp
  rw [← hp]
  change reconstruct R w n N
    (fun k q => if supportedPattern w N A k then coordinateMap R w n N p k q else 0) = _
  rw [reconstruct, reconstruct, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [keepVariables_monomial]
  by_cases hs : supportedPattern w N A a.1 <;> simp [hs]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem basis_coeff_keep (f : O → HallLittlewoodFractionR3.Coeff →+* R)
    (hw : ∀ o, 0 < w o) (A : Finset O) (p : space R w n N) (i : Index w n N) :
    (basis h hb R f w n N hw).repr (keepVector R w n N A p) i =
      if supportedPattern w N A i.1 then (basis h hb R f w n N hw).repr p i else 0 := by
  unfold basis
  simp only [Module.Basis.map_repr, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Pi.basis_repr]
  change (blockBasis h hb R f w n N i.1).repr
    (coordinateMap R w n N (keepVector R w n N A p) i.1) i.2 = _
  rw [coordinates_keepVector]
  by_cases hs : supportedPattern w N A i.1
  · simp only [hs, if_true]
    rfl
  · simp only [hs, if_false]
    change (blockBasis h hb R f w n N i.1).repr 0 i.2 = 0
    simp

theorem normalized_coeff_keep (f : ℚ →+* R) (hw : ∀ o, 0 < w o)
    (Q : ℚ) (hQ : Q ≠ 0) (A : Finset O)
    (p : space R w n N) (i : Index w n N) :
    (MultialphabetNormalizedBaseChangeR3.normalizedBasis h hb f w n N hw Q hQ).repr
        (keepVector R w n N A p) i =
      if supportedPattern w N A i.1 then
        (MultialphabetNormalizedBaseChangeR3.normalizedBasis h hb f w n N hw Q hQ).repr p i
      else 0 := by
  rw [MultialphabetNormalizedBaseChangeR3.normalizedBasis_repr,
    MultialphabetNormalizedBaseChangeR3.normalizedBasis_repr]
  unfold MultialphabetNormalizedBaseChangeR3.orbitBasis
  rw [basis_coeff_keep]
  split_ifs <;> simp

end Feit.MultialphabetSupportProjectionR6
