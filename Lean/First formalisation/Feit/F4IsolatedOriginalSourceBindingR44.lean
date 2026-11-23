import Feit.F4SplitOriginalSourceInputsR44
import Feit.F4InvolutionOriginalSourceCasesR44

/-! The original F4 nonidentity isolated case exhaustion for the ordinary
field action. The literal original parameter and its Lusztig series index
each source request. Bonnafe's class/root identification and semisimple
prime-to-p order are separate from the actual Jordan, torus and HC source
specializations. The residue choices and all occurrences are derived.
No original-character extension, occurrence or relation is a source field.
The characteristic-two full inertia and equal-label extension remain the
separate R44 gamma/equal conclusions; this theorem proves the field-action
relation in the manuscript's isolated-field proposition. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4IsolatedOriginalSourceBindingR44
open CyclicAutomorphismAmbient LangFixedTransporterR3
open G2IsolatedRationalInversionR30 G2IsolatedFieldParameterR30
open F4NonsplitOriginalSourceBindingR44 F4SplitOriginalSourceInputsR44
open F4InvolutionOriginalHCSourceR44 (InvolutionClass)

inductive IsolatedClass where
  | involution : InvolutionClass → IsolatedClass
  | toral : Kind → IsolatedClass

def classOrder : IsolatedClass → ℕ
  | .involution _ => 2
  | .toral c => parameterOrder c

/-- The two residues are deduced from the precise prime-to-p parameter order. -/
theorem residue_cases (c : Kind) (n : ℕ) (hcop : Nat.Coprime (parameterOrder c) n) :
    n % parameterOrder c = 1 ∨ n % parameterOrder c = parameterOrder c - 1 := by
  cases c
  · change n % 3 = 1 ∨ n % 3 = 2
    have hn : ¬3 ∣ n := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hcop
    have hz : n % 3 ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
    have hl : n % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  · change n % 4 = 1 ∨ n % 4 = 3
    have hcop2 : Nat.Coprime 2 n := hcop.of_dvd_left (by decide : 2 ∣ 4)
    have hn : ¬2 ∣ n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2
    have hz : n % 2 ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
    have hl : n % 4 < 4 := Nat.mod_lt _ (by decide)
    omega

structure NonsplitAt {G Ddual : Type} [Group G] [Fintype G] [Group Ddual]
    (phi : MulAut G) (p f : ℕ) (c : Kind) (psi : MulAut Ddual)
    (t : fixedSubgroup (psi ^ f)) (series : fixedSubgroup (psi ^ f) → Set (Irr G)) where
  parameter : fixedSubgroup (psi ^ f)
  parameter_order : orderOf parameter = parameterOrder c
  jordanSource : F4IsolatedJordanAdapterR34.JordanSource parameter phi (parameterOrder c)
    (factorDegrees c (p ^ f))
  field_power : jordanSource.fieldPower = p
  field_parameter : jordanSource.fieldParameter = fieldParameter
    (psi ^ f) psi (power_commutes psi f) parameter
  splitTorus : Subgroup Ddual
  torus_frobenius : ∀ z : splitTorus, psi (z : Ddual) = (z : Ddual) ^ p
  longest : Ddual
  longest_inversion : ∀ z : splitTorus, longest * (z : Ddual) * longest⁻¹ = (z : Ddual)⁻¹
  torusConjugator : Ddual
  torus_membership : torusConjugator * (parameter : Ddual) * torusConjugator⁻¹ ∈ splitTorus
  centralizer_lang : Function.Surjective (lang (centralizerFrobenius (psi ^ f) parameter))
  power_centralizer_lang : Function.Surjective
    (lang (centralizerFrobenius (psi ^ f) (parameter ^ p)))
  geometric : Ddual
  geometric_conjugacy : geometric * (parameter : Ddual) * geometric⁻¹ = (t : Ddual)
  jordan : Labels c ≃ series t
  jordan_trace : ∀ j x, (jordan j).val x = jordanSource.character t j x

structure InvolutionAt {G Ddual : Type} [Group G] [Fintype G] [Group Ddual]
    (phi : MulAut G) (p : ℕ) (c : InvolutionClass)
    (t : Ddual) (series : Ddual → Set (Irr G)) where
  centralizer : Type
  [centralizerGroup : Group centralizer]
  [centralizerFinite : Fintype centralizer]
  jordan : F4InvolutionOriginalHCSourceR44.Labels c ≃ series t
  unipotent : F4InvolutionOriginalHCSourceR44.Labels c → Irr centralizer
  hcSources : ∀ hc : Bool, F4InvolutionOriginalSourceCasesR44.HCInputs
    phi p c t series jordan unipotent hc

attribute [instance] InvolutionAt.centralizerGroup InvolutionAt.centralizerFinite

structure ParameterClassification (p : ℕ) (D : Type) [Group D]
    (isolated : D → Prop) (centralizerClass : D → Option IsolatedClass) : Prop where
  classes : ∀ t, isolated t → t ≠ 1 →
    ∃ c, centralizerClass t = some c ∧ orderOf t = classOrder c
  semisimple_order : ∀ t, isolated t → Nat.Coprime (orderOf t) p

/-- Raw sources are required only for the original class and residue that
actually occurs. The chosen standard parameter is transported inside each
native source application; it is not silently identified with original t. -/
structure OriginalSources {G Ddual : Type} [Group G] [Fintype G] [Group Ddual]
    (phi : MulAut G) (p f : ℕ) (psi : MulAut Ddual)
    (isolated : fixedSubgroup (psi ^ f) → Prop)
    (centralizerClass : fixedSubgroup (psi ^ f) → Option IsolatedClass)
    (series : fixedSubgroup (psi ^ f) → Set (Irr G)) : Prop where
  involution : ∀ t, isolated t → t ≠ 1 → ∀ c,
    centralizerClass t = some (.involution c) →
    Nonempty (InvolutionAt phi p c t series)
  split_fixed : ∀ t, isolated t → t ≠ 1 → ∀ c,
    centralizerClass t = some (.toral c) → p ^ f % parameterOrder c = 1 →
    p % parameterOrder c = 1 → ∀ chi ∈ series t,
    Nonempty (FixedAt phi p f c (psi ^ f) t series chi)
  split_opposite : ∀ t, isolated t → t ≠ 1 → ∀ c,
    centralizerClass t = some (.toral c) → p ^ f % parameterOrder c = 1 →
    p % parameterOrder c = parameterOrder c - 1 → ∀ chi ∈ series t,
    Nonempty (OppositeAt phi p f c (psi ^ f) t series chi)
  nonsplit : ∀ t, isolated t → t ≠ 1 → ∀ c,
    centralizerClass t = some (.toral c) →
    p ^ f % parameterOrder c = parameterOrder c - 1 →
    Nonempty (NonsplitAt phi p f c psi t series)

/-- All original nonidentity isolated F4 series have the field-action
relation, conditional only on the stated classification and raw sources. -/
theorem original_isolated_field_relation
    {G Ddual : Type} [Group G] [Fintype G] [Nontrivial G] [Group Ddual]
    (phi : MulAut G) (p f : ℕ) (psi : MulAut Ddual)
    (hq : 2 ≤ p ^ f) (horder : orderOf phi = f)
    (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action phi))
    (isolated : fixedSubgroup (psi ^ f) → Prop)
    (centralizerClass : fixedSubgroup (psi ^ f) → Option IsolatedClass)
    (series : fixedSubgroup (psi ^ f) → Set (Irr G))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (C : ParameterClassification p (fixedSubgroup (psi ^ f)) isolated centralizerClass)
    (B : OriginalSources phi p f psi isolated centralizerClass series)
    (t : fixedSubgroup (psi ^ f)) (ht : isolated t) (hne : t ≠ 1)
    (chi : Irr G) (hchi : chi ∈ series t)
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T) :
    Nonempty (CyclotomicMatchedPairRealization G chi.realization
      (CyclicLiftSourceTransportR14.action phi).range) := by
  obtain ⟨cls,hcls,hord⟩ := C.classes t ht hne
  cases cls with
  | involution c =>
    obtain ⟨d⟩ := B.involution t ht hne c hcls
    obtain ⟨_,Q,_⟩ := F4InvolutionOriginalSourceCasesR44.original_involution_relation
      phi p c t series d.jordan d.unipotent d.hcSources hfaith hBrauer chi hchi
    exact ⟨Q⟩
  | toral c =>
    have hcop : Nat.Coprime (parameterOrder c) p := by
      simpa only [hord,classOrder] using C.semisimple_order t ht
    rcases residue_cases c (p ^ f) (hcop.pow_right f) with hsplit | hnonsplit
    · rcases residue_cases c p hcop with hfixed | hopposite
      · obtain ⟨d⟩ := B.split_fixed t ht hne c hcls hsplit hfixed chi hchi
        obtain ⟨Q,_⟩ := fixed_relation phi p f c (psi ^ f) t series chi
          hseries horder hfaith hBrauer hchi d hfixed
        exact ⟨Q⟩
      · obtain ⟨d⟩ := B.split_opposite t ht hne c hcls hsplit hopposite chi hchi
        obtain ⟨Q,_⟩ := opposite_relation phi p f c (psi ^ f) t series chi
          hseries horder hfaith hBrauer hchi d hopposite hsplit
        exact ⟨Q⟩
    · obtain ⟨d⟩ := B.nonsplit t ht hne c hcls hnonsplit
      obtain ⟨_,U,_,_,Q,_⟩ := F4NonsplitOriginalSourceBindingR44.original_relation_from_series
        c p f hq hnonsplit phi horder hfaith psi d.parameter t d.parameter_order
        d.jordanSource d.field_power d.field_parameter d.splitTorus d.torus_frobenius
        d.longest d.longest_inversion d.torusConjugator d.torus_membership
        d.centralizer_lang d.power_centralizer_lang d.geometric d.geometric_conjugacy
        (series t) d.jordan d.jordan_trace chi hchi (hBrauer _) (hBrauer _)
      exact ⟨Q⟩

end Feit.F4IsolatedOriginalSourceBindingR44
