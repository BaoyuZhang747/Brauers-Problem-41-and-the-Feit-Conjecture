import Feit.LocalGlobalDecompositionReturns
import Feit.LocalGlobalCharacterSubgroup
import Feit.CyclotomicLocalKummer
import Feit.LocalGlobalDyadicAmbient

/-!
# The dyadic local-global extension case from actual completions

One prescribed compatible local model above two supplies a single return on
its decomposition group.  Its literal closure preimage has full dyadic action
by the proved inertia calculation.  Together with the proved pointwise local
coverage this yields one global character extension.  Neither pointwise
returns nor the decomposition image is an additional hypothesis.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.LocalGlobalDyadicFromCompletions

open NumberField IsDedekindDomain
open LocalGlobalFiniteCharacterReturns

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (θ : Irr N)
  (n : ℕ) [NeZero n] (E : IntermediateField ℚ ℂ) [NumberField E]
  [hcyclo : IsCyclotomicExtension {n} ℚ E]
  (K : IntermediateField ℚ ℂ) (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
  (hθ : θ.field ≤ K) (hvalues : ∀ X : Irr A, X.field ≤ E)
  (g : A ⧸ N) (hg : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers g)
  (t : cyclotomicClosureˣ) (htE : (t : cyclotomicClosure).val ∈ E)
  (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)

include hθ hcyclo

/-- The third source branch for a specified finite cyclotomic ambient. -/
theorem exists_returns_odd_base
    (h : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ x : N, θ (conjugationAction N a x) = θ x)
    {r c q : ℕ} (hr : Odd r) (hKr : K ≤ cyclotomicField r)
    (hrn : r ∣ n) (hn : n = 2 ^ (c + 1) * q) (hq : Odd q)
    (hmn : Nat.card (A ⧸ N) ∣ n)
    (S : Finset (HeightOneSpectrum (𝓞 (IntermediateField.restrict hKE))))
    (models : ∀ v : HeightOneSpectrum (𝓞 (IntermediateField.restrict hKE)),
      CyclotomicLocalKummer.LocalModel (IntermediateField.restrict hKE) E v)
    (hlocal : ∀ v ∉ S, (models v).LocalReturns
      (fun X : CharacterExtensions N θ => value E X.val (hvalues X.val))
      (unit E t htE : E) (CyclicKummerCharacterEquations.exponent N g hg))
    (v₂ : HeightOneSpectrum (𝓞 (IntermediateField.restrict hKE)))
    (hv₂ : v₂.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}))
    (hlocal₂ : (models v₂).LocalReturns
      (fun X : CharacterExtensions N θ => value E X.val (hvalues X.val))
      (unit E t htE : E) (CyclicKummerCharacterEquations.exponent N g hg)) :
    ∃ X : CharacterExtensions N θ,
      ∀ σ : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup,
        Irr.galoisConjugate h σ.val X.val = X.val.twist
          ((CyclotomicKummerCocycle.line hg K (hKE.trans hE) t ht σ).comp
            (QuotientGroup.mk' N)) := by
  let : IsGalois ℚ E := IsCyclotomicExtension.isGalois {n} ℚ E
  have : NeZero r := ⟨hr.pos.ne'⟩
  let P := (models v₂).place.asIdeal
  have : P.IsMaximal := inferInstance
  have : P.LiesOver v₂.asIdeal := (models v₂).liesOver
  have : v₂.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := hv₂
  have : P.LiesOver (Ideal.span {(2 : ℤ)}) :=
    Ideal.LiesOver.trans P v₂.asIdeal (Ideal.span {(2 : ℤ)})
  let D := FinitePlaceGalois.decompositionGroup (IntermediateField.restrict hKE) E
    (models v₂).place
  let Δ := CyclotomicClosureInertia.preimage K E hKE hE D
  apply LocalGlobalCharacterReturns.exists_of_pointwise_subgroup
    N θ K (hKE.trans hE) hθ g hg t ht h hinv ?_ Δ ?_ ?_
  · apply LocalGlobalFiniteCharacterReturns.pointwise_returns
      N θ K E hKE hE hvalues g hg t htE ht h
    exact CyclotomicLocalKummer.pointwise_returns n E
      (IntermediateField.restrict hKE) S models
      (fun X : CharacterExtensions N θ => value E X.val (hvalues X.val))
      (unit E t htE : E) (CyclicKummerCharacterEquations.exponent N g hg) hlocal
  · have hζ := CanonicalCyclicExtension.primitiveRoot_isPrimitive (Nat.card (A ⧸ N))
    have hζE : (CanonicalCyclicExtension.primitiveRoot (Nat.card (A ⧸ N)) : ℂ) ∈ E := by
      apply IsCyclotomicExtension.mem_of_pow_eq_one (S := {n}) E.toSubalgebra
        (Set.mem_singleton n) (NeZero.ne n)
      obtain ⟨k, rfl⟩ := hmn
      rw [pow_mul]
      have hz : (CanonicalCyclicExtension.primitiveRoot (Nat.card (A ⧸ N)) : ℂ) ^
          Nat.card (A ⧸ N) = 1 :=
        congrArg (fun x : cyclotomicClosure => (x : ℂ)) hζ.pow_eq_one
      rw [hz, one_pow]
    exact CyclotomicClosureInertia.decomposition_preimage_primary_image
      K E hKE hE n P hrn hr
      (CyclotomicClosureInertia.restrict_base_le_roots K E hKE n hrn hKr)
      hn hq hmn (Nat.ordProj_dvd (Nat.card (A ⧸ N)) 2) hζ hζE
  · apply LocalGlobalDecompositionReturns.subgroup_returns
      N θ K E hKE hE hvalues g hg t htE ht h D
    exact (models v₂).decomposition_returns
      (fun X : CharacterExtensions N θ => value E X.val (hvalues X.val))
      (unit E t htE : E) (CyclicKummerCharacterEquations.exponent N g hg) hlocal₂

end Feit.LocalGlobalDyadicFromCompletions

namespace Feit.LocalGlobalCyclotomicAmbient.DyadicAmbient

open NumberField IsDedekindDomain LocalGlobalFiniteCharacterReturns

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (θ : Irr N)
  (K : IntermediateField ℚ ℂ) (hθ : θ.field ≤ K)
  (g : A ⧸ N) (hg : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers g)
  (t : cyclotomicClosureˣ)
  (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)
  {r : ℕ} (hr : Odd r) (hKr : K ≤ cyclotomicField r)
  (D : DyadicAmbient A K (t : cyclotomicClosure) (Nat.card (A ⧸ N)) r)

instance field_numberField : NumberField D.toAmbient.field where
  to_charZero := inferInstance
  to_finiteDimensional := D.toAmbient.field_finiteDimensional

include hθ hr hKr in
/-- The actual ambient packet discharges every numerical, character-value,
and parameter-containment premise in the dyadic completion theorem. -/
theorem exists_returns
    (h : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ x : N, θ (conjugationAction N a x) = θ x)
    (S : Finset (HeightOneSpectrum (𝓞 (IntermediateField.restrict D.base_le))))
    (models : ∀ v : HeightOneSpectrum (𝓞 (IntermediateField.restrict D.base_le)),
      CyclotomicLocalKummer.LocalModel (IntermediateField.restrict D.base_le) D.toAmbient.field v)
    (hlocal : ∀ v ∉ S, (models v).LocalReturns
      (fun X : CharacterExtensions N θ => value D.toAmbient.field X.val
        (D.toAmbient.character_field_le X.val))
      (unit D.toAmbient.field t D.parameter_mem : D.toAmbient.field)
      (CyclicKummerCharacterEquations.exponent N g hg))
    (v₂ : HeightOneSpectrum (𝓞 (IntermediateField.restrict D.base_le)))
    (hv₂ : v₂.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}))
    (hlocal₂ : (models v₂).LocalReturns
      (fun X : CharacterExtensions N θ => value D.toAmbient.field X.val
        (D.toAmbient.character_field_le X.val))
      (unit D.toAmbient.field t D.parameter_mem : D.toAmbient.field)
      (CyclicKummerCharacterEquations.exponent N g hg)) :
    ∃ X : CharacterExtensions N θ,
      ∀ σ : (IntermediateField.restrict
        (D.base_le.trans D.toAmbient.field_le_closure)).fixingSubgroup,
        Irr.galoisConjugate h σ.val X.val = X.val.twist
          ((CyclotomicKummerCocycle.line hg K
            (D.base_le.trans D.toAmbient.field_le_closure) t ht σ).comp
            (QuotientGroup.mk' N)) := by
  let : NeZero D.index := ⟨D.index_pos.ne'⟩
  let : IsCyclotomicExtension {D.index} ℚ D.toAmbient.field :=
    cyclotomicField_isCyclotomicExtension D.index
  exact LocalGlobalDyadicFromCompletions.exists_returns_odd_base
    N θ D.index D.toAmbient.field K D.base_le D.toAmbient.field_le_closure
    hθ D.toAmbient.character_field_le g hg t D.parameter_mem ht h hinv
    hr hKr D.base_index_dvd D.index_decomposition D.oddPart_odd
    D.quotient_order_dvd S models hlocal v₂ hv₂ hlocal₂

end Feit.LocalGlobalCyclotomicAmbient.DyadicAmbient
