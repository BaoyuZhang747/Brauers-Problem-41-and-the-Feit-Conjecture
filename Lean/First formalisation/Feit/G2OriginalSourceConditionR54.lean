import Feit.OrdinaryFieldOriginalInputsR54
import Feit.G2CharacteristicThreeOriginalInputsR54
import Feit.G2IsolatedOriginalSourceBindingR44
import Feit.OriginalProperLeviInputsR43
import Feit.IrrSourceConditionAssemblyR54

/-! Original G2 case assembly on the SAME actual character and cover.
The five constructors contain raw original geometry, occurrence, cohomology
and source dictionaries. No matched pair, extension or family source outcome
is a constructor argument. Producing a constructor for each original character
is the separate original classification/application obligation.

This finite-model interface uses Type0 carriers, as do its algebraic models.
The existing stronger order-twelve ordinary lower conclusion is consumed only
for its matched pair; it is not changed or replaced in the parent theorem. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.G2OriginalSourceConditionR54
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open G2IsolatedRationalInversionR30 G2IsolatedClassificationApplicationR43
open LangFixedTransporterR3 G2OriginalIsolatedNonsplitR30

variable {T M : Type} [Group T] [Group M]

/-- Identify the two actual full stabilizers using the SAME trace function. -/
theorem realization_stabilizer (psi : Irr M) :
    characterStabilizer psi = psi.realization.automorphismStabilizer := by
  ext a
  change (∀ m, psi (a m) = psi m) ↔
    (∀ m, psi.realization.character (a m) = psi.realization.character m)
  rw [Irr.realization_character]

/-- Preserve the actual normal character and full actor under the chosen
model isomorphism. The upper/lower matrices are those of the retained pair. -/
def onTrace (psi : Irr M) (chi : Irr T) (e : M ≃* T)
    (htrace : ∀ m, psi m = chi (e m))
    (P : CyclotomicMatchedPairRealization M psi.realization (characterStabilizer psi)) :
    CyclotomicMatchedPairRealization T chi.realization chi.realization.automorphismStabilizer := by
  have ht : ∀ m, psi.realization.character m = chi.realization.character (e m) := by
    intro m
    simpa only [Irr.realization_character] using htrace m
  have hactor : (characterStabilizer psi).map (MulAut.congr e).toMonoidHom =
      chi.realization.automorphismStabilizer := by
    rw [realization_stabilizer]
    exact TypeASourceTransportR43.stabilizer_map_of_trace chi.realization e ht
  exact TypeASourceTransportR43.onEquiv P chi.realization e ht _ hactor

/-- The original five source routes, with a literal model equivalence and
trace equality for this chi. Every branch conclusion is constructed below. -/
inductive RawCase (T : Type) [Group T] (chi : Irr T) : Type 1 where
  | ordinaryToral
      {F0 L : Type} [Field F0] [Fintype F0] [Field L] [Algebra F0 L] [IsAlgClosed L]
      {G : Grp (Over (Spec (CommRingCat.of L)))} {sigma : End G}
      {f : ℕ} {hf : 0 < f} [Fintype (fixed (pointEnd L sigma) f)]
      {p : ℕ} {psi : Irr (fixed (pointEnd L sigma) f)}
      (D : OrdinaryFieldOriginalInputsR54.Toral F0 L G sigma f hf p psi)
      (e : fixed (pointEnd L sigma) f ≃* T)
      (htrace : ∀ m, psi m = chi (e m)) : RawCase T chi
  | ordinaryNontoral
      {F0 L : Type} [Field F0] [Fintype F0] [Field L] [Algebra F0 L] [IsAlgClosed L]
      {G : Grp (Over (Spec (CommRingCat.of L)))} {sigma : End G}
      {f : ℕ} {hf : 0 < f} [Fintype (fixed (pointEnd L sigma) f)]
      {p : ℕ} {psi : Irr (fixed (pointEnd L sigma) f)}
      (C : OrdinaryFieldOriginalInputsR54.Common F0 L G sigma f hf p psi)
      (D : OrdinaryFieldOriginalInputsR54.Nontoral F0 L G sigma f hf p psi C)
      (uniformData : OrdinaryFieldOriginalInputsR54.UniformDataType F0 L G sigma f hf p psi C
        D.quotient D.quotientAction D.quotientCharacter D.quotientInput D.fullScalar D.q0)
      (uniformCompare : OrdinaryFieldOriginalInputsR54.UniformComparisonType F0 L G sigma f hf p psi C)
      (e : fixed (pointEnd L sigma) f ≃* T)
      (htrace : ∀ m, psi m = chi (e m)) : RawCase T chi
  | characteristicThree
      {F L : Type} [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
      {G : Grp (Over (Spec (CommRingCat.of L)))} {sigma : End G}
      {f : ℕ} {hf : 0 < f} [Fintype (fixed (pointEnd L sigma) (2 * f))]
      {psi : Irr (fixed (pointEnd L sigma) (2 * f))}
      (D : G2CharacteristicThreeOriginalInputsR54.Data F L G sigma f hf)
      (hmember : G2CharacteristicThreeOriginalInputsR54.Member F L G sigma f hf D psi)
      (e : fixed (pointEnd L sigma) (2 * f) ≃* T)
      (htrace : ∀ m, psi m = chi (e m)) : RawCase T chi
  | isolated
      {p : ℕ} {L : Type} [Field L] [Fact p.Prime] [IsAlgClosed L] [CharP L p]
      {G : Grp (Over (Spec (CommRingCat.of L)))} {sigma : End G}
      {Gdual : Grp (Over (Spec (CommRingCat.of L)))} {sigmaDual : End Gdual}
      {hdual : Function.Bijective (pointEnd L sigmaDual)}
      {f r : ℕ} {hr : 0 < r} [Fintype (fixed (pointEnd L sigma) r)]
      (hperiod : (p = 3 ∧ r = 2 * f) ∨ (p ≠ 3 ∧ r = f))
      (hq : 3 ≤ p ^ f)
      (A : G2OriginalIsolatedOddR29.FieldRecognition (automorphism (pointEnd L sigma) r hr) r)
      (hcard : Nat.card (fixed (pointEnd L sigma) r) =
        (p ^ f) ^ 6 * ((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 6 - 1))
      (isolated : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) → Prop)
      (series : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) →
        Set (Irr (fixed (pointEnd L sigma) r)))
      (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
      (C : ParameterClassification p
        (fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f)) isolated)
      (B : G2IsolatedOriginalSourceBindingR44.OriginalSources
        p L G sigma Gdual sigmaDual hdual f r hr isolated series)
      (t : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f))
      (ht : isolated t) (hne : t ≠ 1)
      {psi : Irr (fixed (pointEnd L sigma) r)} (hpsi : psi ∈ series t)
      (hBrauer : ∀ (X : Type) [Group X] [Finite X], BrauerRealisationInput X)
      (e : fixed (pointEnd L sigma) r ≃* T)
      (htrace : ∀ m, psi m = chi (e m)) : RawCase T chi
  | properLevi
      {K k : Type} [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
      {p : ℕ} [CharP k p]
      {H G : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G} [Mono i.hom.hom]
      {FH : End H} {F : End G} [Fintype (fixedPoints k F)]
      {phi : MulAut (fixedPoints k F)} {psi : Irr (fixedPoints k F)}
      {I : Type} [MulAction (Subgroup.zpowers phi) I]
      {label : Irr (fixedPoints k F) → I}
      (D : OriginalProperLeviInputsR43.Input K k (p := p) H G i FH F phi psi label)
      (hp : p.Prime) (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
      (hBrauer : ∀ (X : Type) [Group X] [Finite X], BrauerRealisationInput X)
      (e : fixedPoints k F ≃* T)
      (htrace : ∀ m, psi m = chi (e m)) : RawCase T chi

/-- Exhaust the supplied actual original case by deriving its retained
branch pair, then transport that same pair and full actor to chi. -/
theorem full_stabilizer (chi : Irr T) (D : RawCase T chi) :
    Nonempty (CyclotomicMatchedPairRealization T chi.realization
      chi.realization.automorphismStabilizer) := by
  cases D with
  | ordinaryToral D e ht =>
      obtain ⟨P, _⟩ := OrdinaryFieldOriginalInputsR54.toral_relation _ _ _ _ _ _ _ _ D
      exact ⟨onTrace _ chi e ht P⟩
  | ordinaryNontoral C D uniformData uniformCompare e ht =>
      obtain ⟨P, _⟩ := OrdinaryFieldOriginalInputsR54.nontoral_relation _ _ _ _ _ _ _ _ C D uniformData uniformCompare
      exact ⟨onTrace _ chi e ht P⟩
  | characteristicThree D hm e ht =>
      obtain ⟨P⟩ := G2CharacteristicThreeOriginalInputsR54.relation _ _ _ _ _ _ D _ hm
      exact ⟨onTrace _ chi e ht P⟩
  | isolated hp hq A hc iso series hs C B t ht hn hpsi hBrauer e he =>
      obtain ⟨P⟩ := G2IsolatedOriginalSourceBindingR44.original_isolated_relation
        _ _ _ _ _ _ _ _ _ _ hp hq A hc iso series hs C B t ht hn _ hpsi hBrauer
      exact ⟨onTrace _ chi e he P⟩
  | properLevi D hp hLang hBrauer e ht =>
      obtain ⟨P⟩ := OriginalProperLeviInputsR43.original_relation _ _ _ _ _ _ _ _ _ _ hp hLang hBrauer D
      exact ⟨onTrace _ chi e ht P⟩

/-- The complete prescribed-subgroup source conclusion follows only after
the original all-character raw-case construction has actually been supplied. -/
theorem source_condition
    (hcases : ∀ chi : Irr T, Nonempty (RawCase T chi)) : CyclotomicSourceCondition T := by
  apply IrrSourceConditionAssemblyR54.sourceCondition_of_irr_fullStabilizer
  intro chi
  obtain ⟨D⟩ := hcases chi
  exact full_stabilizer chi D

/-- The selected cover is the actual cover of this simple group; the raw
case producer is not replaced by a family-source premise. -/
theorem has_source (S : NonabelianFiniteSimpleGroup.{0}) (C : FiniteUniversalCover S)
    (hcases : ∀ chi : Irr C.Carrier, Nonempty (RawCase C.Carrier chi)) :
    HasCyclotomicSource S :=
  ⟨C, source_condition hcases⟩

end Feit.G2OriginalSourceConditionR54
