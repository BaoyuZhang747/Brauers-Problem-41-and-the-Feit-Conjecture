import Feit.G2OrderTwoOriginalHCSourceR44
import Feit.G2SplitOriginalSeriesBindingR44
import Feit.G2SplitRawSourceCoreR44
import Feit.G2IsolatedClassificationApplicationR43

/-!
Original nonidentity isolated G2 source binding at one literal dual group,
one original parameter t and its rational Lusztig series. Branch source
records contain the precise existing geometric/Jordan/HC dictionaries but
no selected-character occurrence or relation. The order-two HC occurrence
is derived from canonical centralizer scalar products; the split occurrence
is derived likewise. Original t-series membership is transported through
constructed rational representatives before any native endpoint is used.

The final theorem constructs the old OriginalSourceBinding and then applies
the already checked classification/residue exhaustion. Thus it no longer
assumes the original occurrence packets. The actual original source records
remain precise cited inputs; this is not a construction of reductive-group
theory or an unconditional whole-G2 theorem.
-/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.G2IsolatedOriginalSourceBindingR44
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open LangFixedTransporterR3 G2IsolatedRationalInversionR30
open G2OriginalIsolatedNonsplitR30 G2IsolatedJordanAdapterR30
open G2IsolatedFieldParameterR30 G2OrderTwoOriginalCallerR31
open G2OrderTwoOriginalSeriesBindingR44 G2OrderTwoNonsplitOriginalUnionR43
open G2IsolatedClassificationApplicationR43


/-- Raw canonical order-two data for the original parameter, without any
selected-character or HC occurrence assumption. -/
structure OrderTwoAt 
    (p : ℕ) (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual))
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    (t : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f))
    (series : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) → Set (Irr (fixed (pointEnd L sigma) r))) where
  parameter : fixed (pointEnd L sigmaDual) f
  parameter_order : orderOf parameter = 2
  geometric : base L ⟶ Gdual.X
  geometric_conjugacy : geometric * (parameter : base L ⟶ Gdual.X) * geometric⁻¹ = (t : base L ⟶ Gdual.X)
  centralizer_lang : Function.Surjective (lang (centralizerFrobenius
    ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) (fixedPowerEquiv (pointEnd L sigmaDual) hdual f parameter)))
  borel : QuadraticBorelData (automorphism (pointEnd L sigma) r hr)
  jordanSource : G2OrderTwoJordanRationalityR30.Source (T := fixed (pointEnd L sigma) r) parameter
  relativeWeyl : Type
  [commutativeWeyl : CommGroup relativeWeyl]
  centralizer : Type
  [centralizerGroup : Group centralizer]
  [centralizerFinite : Fintype centralizer]
  unipotent : (Fin 2 × Fin 2) → Irr centralizer
  centralInduction : Fin 3 → centralizer → ℂ
  scalar_product : ∀ i j, characterInnerProduct (jordanSource.character j : fixed (pointEnd L sigma) r → ℂ)
    (inducedCharacterFunction borel.B (fun b => (borelCharacter borel i b : ℂ))) =
    characterInnerProduct (unipotent j : centralizer → ℂ) (centralInduction i)
  central_multiplicity : ∀ i j,
    characterInnerProduct (unipotent j : centralizer → ℂ) (centralInduction i) = 1
  modelTransport : ∀ i j (psi : MulAut (fixed (pointEnd L sigma) r)) (V : Type)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (mu : Representation ℂ (Ambient psi) V),
    (∀ g, mu.character (SemidirectProduct.inl g) =
      inducedCharacterFunction borel.B (fun b => (borelCharacter borel i b : ℂ)) g) →
    characterInnerProduct (jordanSource.character j : fixed (pointEnd L sigma) r → ℂ)
      (inducedCharacterFunction borel.B (fun b => (borelCharacter borel i b : ℂ))) ≠ 0 →
    Nonempty (FullHeckeModel psi (jordanSource.character j) mu relativeWeyl)
  jordan : (Fin 2 × Fin 2) ≃ series (fixedPowerEquiv (pointEnd L sigmaDual) hdual f parameter)
  jordan_trace : ∀ j x, (jordan j).val x = jordanSource.character j x

attribute [instance] OrderTwoAt.commutativeWeyl OrderTwoAt.centralizerGroup
  OrderTwoAt.centralizerFinite

theorem order_two_inputs 
    (p : ℕ) (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual))
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    (t : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f))
    (series : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) → Set (Irr (fixed (pointEnd L sigma) r)))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (d : OrderTwoAt p L G sigma Gdual sigmaDual hdual f r hr t series)
    (chi : Irr (fixed (pointEnd L sigma) r)) (hchi : chi ∈ series t) :
    Nonempty (OrderTwoInputs L G sigma f r hr chi) := by
  let e := fixedPowerEquiv (pointEnd L sigmaDual) hdual f
  have hseries' : ∀ v x, series (e (v * x * v⁻¹)) = series (e x) := by
    intro v x
    rw [map_mul, map_mul, map_inv]
    exact hseries (e v) (e x)
  have hchi' : chi ∈ series (e (e.symm t)) := by
    exact Eq.mpr (congrArg (fun x => chi ∈ series x) (e.apply_symm_apply t)) hchi
  have hocc : ∃ j : Fin 2 × Fin 2, d.jordanSource.character j = chi :=
    G2OrderTwoOriginalSeriesBindingR44.original_series_occurrence
      (pointEnd L sigmaDual) hdual f d.parameter (e.symm t) d.geometric
      d.geometric_conjugacy d.centralizer_lang (fun x => series (e x)) hseries'
      d.jordanSource d.jordan d.jordan_trace chi hchi'
  let H := G2OrderTwoOriginalHCSourceR44.heckeSource d.borel d.parameter
    d.jordanSource d.relativeWeyl d.unipotent d.centralInduction
    d.scalar_product d.central_multiplicity d.modelTransport
  exact ⟨{
    borel := d.borel
    dual := Gdual
    dualFrobenius := sigmaDual
    parameter := d.parameter
    parameter_order := d.parameter_order
    jordan := d.jordanSource
    relativeWeyl := d.relativeWeyl
    commutativeWeyl := d.commutativeWeyl
    hecke := H
    occurrence := hocc }⟩


/-- Raw nonsplit data at one chosen representative of the SAME original
rational parameter; canonical occurrence at that representative is absent. -/
structure NonsplitAt 
    (p : ℕ) (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual))
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    (t : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f))
    (series : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) → Set (Irr (fixed (pointEnd L sigma) r))) where
  parameter : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f)
  parameter_order : orderOf parameter = 3
  jordanSource : JordanSource parameter (automorphism (pointEnd L sigma) r hr) (p ^ f)
  field_power : jordanSource.fieldPower = p
  field_parameter : jordanSource.fieldParameter = fieldParameter ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f)
    (dualPointFrobenius L Gdual sigmaDual hdual)
    (power_commutes (dualPointFrobenius L Gdual sigmaDual hdual) f) parameter
  splitTorus : Subgroup (base L ⟶ Gdual.X)
  torus_frobenius : ∀ x : splitTorus,
    dualPointFrobenius L Gdual sigmaDual hdual (x : base L ⟶ Gdual.X) = (x : base L ⟶ Gdual.X) ^ p
  longest : base L ⟶ Gdual.X
  longest_inverts : ∀ x : splitTorus, longest * (x : base L ⟶ Gdual.X) * longest⁻¹ = (x : base L ⟶ Gdual.X)⁻¹
  conjugator : base L ⟶ Gdual.X
  parameter_in_torus : conjugator * (parameter : base L ⟶ Gdual.X) * conjugator⁻¹ ∈ splitTorus
  centralizer_lang : Function.Surjective (lang (centralizerFrobenius ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) parameter))
  power_centralizer_lang : Function.Surjective
    (lang (centralizerFrobenius ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) (parameter ^ p)))
  geometric : base L ⟶ Gdual.X
  geometric_conjugacy : geometric * (parameter : base L ⟶ Gdual.X) * geometric⁻¹ = (t : base L ⟶ Gdual.X)
  jordan : Fin 3 ≃ series t
  jordan_trace : ∀ j x, (jordan j).val x = jordanSource.character t j x

theorem nonsplit_inputs 
    (p : ℕ) (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual))
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    (t : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f))
    (series : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) → Set (Irr (fixed (pointEnd L sigma) r))) (hqmod : p ^ f % 3 = 2)
    (d : NonsplitAt p L G sigma Gdual sigmaDual hdual f r hr t series)
    (chi : Irr (fixed (pointEnd L sigma) r)) (hchi : chi ∈ series t) :
    Nonempty (NonsplitInputs p L G sigma f r hr chi) := by
  have hocc : ∃ j : Fin 3, d.jordanSource.character d.parameter j = chi :=
    G2NonsplitOriginalSeriesBindingR43.original_series_occurrence ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f)
      d.parameter t (automorphism (pointEnd L sigma) r hr) (p ^ f) d.jordanSource d.geometric
      d.geometric_conjugacy d.centralizer_lang (series t) d.jordan d.jordan_trace chi hchi
  exact ⟨{
    residue := hqmod
    dual := Gdual
    dualFrobenius := sigmaDual
    dual_bijective := hdual
    parameter := d.parameter
    parameter_order := d.parameter_order
    jordan := d.jordanSource
    field_power := d.field_power
    field_parameter := d.field_parameter
    splitTorus := d.splitTorus
    torus_frobenius := d.torus_frobenius
    longest := d.longest
    longest_inverts := d.longest_inverts
    conjugator := d.conjugator
    parameter_in_torus := d.parameter_in_torus
    centralizer_lang := d.centralizer_lang
    power_centralizer_lang := d.power_centralizer_lang
    occurrence := hocc }⟩


/-- Original split data with the original hocc field removed. The only
scalar products supplied are canonical Jordan/centralizer source facts. -/
structure SplitAt 
    (p : ℕ) (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual))
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    (t : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f))
    (series : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) → Set (Irr (fixed (pointEnd L sigma) r))) (chi : Irr (fixed (pointEnd L sigma) r)) where
  raw : G2SplitRawSourceCoreR44.RawInputs (pointEnd L sigma) r hr p (p ^ f) chi
  parameter : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f)
  geometric : base L ⟶ Gdual.X
  geometric_conjugacy : geometric * (parameter : base L ⟶ Gdual.X) * geometric⁻¹ = (t : base L ⟶ Gdual.X)
  centralizer_lang : Function.Surjective (lang (centralizerFrobenius ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) parameter))
  jordan : Fin 3 ≃ series parameter
  centralizer : Type
  [centralizerGroup : Group centralizer]
  [centralizerFinite : Fintype centralizer]
  unipotent : Fin 3 → Irr centralizer
  centralInduction : centralizer → ℂ
  scalar_product : ∀ j, characterInnerProduct
    (G2SplitRawSourceCoreR44.inducedCharacter (pointEnd L sigma) r hr p (p ^ f) chi raw)
    ((jordan j).val : fixed (pointEnd L sigma) r → ℂ) =
    characterInnerProduct centralInduction (unipotent j : centralizer → ℂ)
  central_multiplicity : ∀ j : Fin 3,
    characterInnerProduct centralInduction (unipotent j : centralizer → ℂ) =
      if j = 1 then (2 : ℂ) else 1

attribute [instance] SplitAt.centralizerGroup SplitAt.centralizerFinite

theorem split_inputs 
    (p : ℕ) (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual))
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    (t : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f))
    (series : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) → Set (Irr (fixed (pointEnd L sigma) r)))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (chi : Irr (fixed (pointEnd L sigma) r)) (hchi : chi ∈ series t)
    (d : SplitAt p L G sigma Gdual sigmaDual hdual f r hr t series chi) :
    Nonempty (G2SplitRawSourceR43.Inputs (pointEnd L sigma) r hr p (p ^ f) chi) := by
  have hocc := G2SplitOriginalSeriesBindingR44.original_induced_occurrence
    (pointEnd L sigma) r ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) d.parameter t d.geometric d.geometric_conjugacy
    d.centralizer_lang series hseries d.jordan d.unipotent d.centralInduction
    (G2SplitRawSourceCoreR44.inducedCharacter (pointEnd L sigma) r hr p (p ^ f) chi d.raw)
    d.scalar_product d.central_multiplicity chi hchi
  exact ⟨G2SplitRawSourceCoreR44.withOccurrence (pointEnd L sigma) r hr p (p ^ f)
    chi d.raw hocc⟩


/-- Established source interpretations for the classified original series.
The fields supply raw data only for the branch that actually occurs.
They do not supply the original occurrence packets or the desired relation. -/
structure OriginalSources 
    (p : ℕ) (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual))
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    (isolated : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) → Prop)
    (series : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) → Set (Irr (fixed (pointEnd L sigma) r))) : Prop where
  order_two : ∀ t, isolated t → t ≠ 1 → orderOf t = 2 →
    Nonempty (OrderTwoAt p L G sigma Gdual sigmaDual hdual f r hr t series)
  split : ∀ t, isolated t → t ≠ 1 → orderOf t = 3 → p ^ f % 3 = 1 →
    ∀ chi ∈ series t, Nonempty (SplitAt p L G sigma Gdual sigmaDual hdual f r hr t series chi)
  nonsplit : ∀ t, isolated t → t ≠ 1 → orderOf t = 3 → p ^ f % 3 = 2 →
    Nonempty (NonsplitAt p L G sigma Gdual sigmaDual hdual f r hr t series)

/-- Construct, rather than assume, the original three-branch binding. -/
theorem original_source_binding 
    (p : ℕ) (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual))
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    (isolated : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) → Prop)
    (series : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) → Set (Irr (fixed (pointEnd L sigma) r)))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (B : OriginalSources p L G sigma Gdual sigmaDual hdual f r hr isolated series) :
    OriginalSourceBinding p L G sigma f r hr (fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f)) isolated series := by
  constructor
  · intro t ht hne hord chi hchi
    obtain ⟨d⟩ := B.order_two t ht hne hord
    exact order_two_inputs p L G sigma Gdual sigmaDual hdual f r hr t series hseries d chi hchi
  · intro t ht hne hord hqmod chi hchi
    obtain ⟨d⟩ := B.split t ht hne hord hqmod chi hchi
    exact split_inputs p L G sigma Gdual sigmaDual hdual f r hr t series hseries chi hchi d
  · intro t ht hne hord hqmod chi hchi
    obtain ⟨d⟩ := B.nonsplit t ht hne hord hqmod
    exact nonsplit_inputs p L G sigma Gdual sigmaDual hdual f r hr t series hqmod d chi hchi

/-- The original nonidentity isolated G2 conclusion from precise cited
classification and raw original sources, with occurrences now derived. -/
theorem original_isolated_relation 
    (p : ℕ) (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual))
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    [Fact p.Prime] [IsAlgClosed L] [CharP L p]
    (hperiod : (p = 3 ∧ r = 2 * f) ∨ (p ≠ 3 ∧ r = f))
    (hq : 3 ≤ p ^ f)
    (A : G2OriginalIsolatedOddR29.FieldRecognition (automorphism (pointEnd L sigma) r hr) r)
    (hcard : Nat.card (fixed (pointEnd L sigma) r) = (p ^ f) ^ 6 * ((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 6 - 1))
    (isolated : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) → Prop)
    (series : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) → Set (Irr (fixed (pointEnd L sigma) r)))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (C : ParameterClassification p (fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f)) isolated)
    (B : OriginalSources p L G sigma Gdual sigmaDual hdual f r hr isolated series)
    (t : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f)) (ht : isolated t) (hne : t ≠ 1)
    (chi : Irr (fixed (pointEnd L sigma) r)) (hchi : chi ∈ series t)
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) r) chi.realization
      (characterStabilizer chi)) := by
  exact G2IsolatedClassificationApplicationR43.original_isolated_relation
    p L G sigma f r hr hperiod hq A hcard (fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f)) isolated series C
    (original_source_binding p L G sigma Gdual sigmaDual hdual f r hr isolated series hseries B) t ht hne chi hchi hBrauer

end Feit.G2IsolatedOriginalSourceBindingR44
