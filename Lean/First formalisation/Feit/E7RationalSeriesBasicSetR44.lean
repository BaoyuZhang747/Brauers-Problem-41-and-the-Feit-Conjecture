import Feit.E7RationalParentConductorR43
import Feit.E7RationalParentInvarianceR43
import Feit.FixedGlobalBlockUniquenessR2

/-! The original basic-set paragraph in e7_pairs.tex, exc:e7-rational-parent.
SFT 16.3 supplies permutation of rational Lusztig series, not pointwise
fixation. The same field-fixed chi and disjoint series force stability of
its whole series. Actual ordinary support transport then makes the literal
union of blocks meeting that series stable in one fixed global convention.
CE 14.4/19.3 supplies only the precise integral-basis identity. These steps
construct BlockBasisAt and feed the SAME-X conductor theorem, rather than
assuming stable block-basis or an extension/field conclusion.
The actual E7 series and the cited basis specialization remain source data. -/

noncomputable section
set_option Elab.async false
namespace Feit.E7RationalSeriesBasicSetR44
open NumberField OrdinaryCharacterAction ResidueBrauerCharacter IntegralFunctionBasis
open SourceCyclicConductorR2 CyclicSemidirectDetectorGeometry

variable {A : Type} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  {T : Type} (series : T → Set (Irr N))
  (hpartition : ∀ i j (chi : Irr N), chi ∈ series i → chi ∈ series j → i = j)
  (perm : A → T → T)
  (hperm : ∀ g t chi, chi ∈ series t →
    Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
  (s : T) (chi : Irr N) (hchi : chi ∈ series s)

include hpartition hperm hchi in
/-- A fixed member determines the fixed rational-series label. -/
theorem parameter_fixed
    (hinv : ∀ g : A, ∀ n : N, chi (MulAut.conjNormal g n) = chi n)
    (g : A) : perm g s = s := by
  have he := hperm g s chi hchi
  rw [(Irr.automorphism_eq_self_iff _ chi).mpr (hinv g)] at he
  exact hpartition (perm g s) s chi he hchi

include hpartition hperm hchi in
/-- SFT permutation plus the same fixed character gives full series stability. -/
theorem series_stable
    (hinv : ∀ g : A, ∀ n : N, chi (MulAut.conjNormal g n) = chi n) :
    IsStable (MulAut.conjNormal : A →* MulAut N) (series s) := by
  intro g psi hpsi
  have hs := hperm g s psi hpsi
  rwa [parameter_fixed N series hpartition perm hperm s chi hchi hinv g] at hs

variable {ell : ℕ} [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell)
  (F : IntermediateField ℚ ℂ) [NumberField F]

/-- The actual blocks meeting this ordinary series, with no abstract labels. -/
def seriesBlocks (B : Set (Irr N)) : Set (ModularBlocks.Block C.field N) :=
  {b | ∃ psi ∈ B, C.OrdinarySupportedAt F b psi}

/-- Transport uses the SAME coefficient field and fixed global convention. -/
theorem seriesBlocks_stable (hSerre : C.SerreLatticeIndependenceInput)
    (B : Set (Irr N))
    (hB : IsStable (MulAut.conjNormal : A →* MulAut N) B) :
    ∀ g : A, ∀ b ∈ seriesBlocks N C F B,
      ModularBlocks.mapBlock (MulAut.conjNormal g) b ∈ seriesBlocks N C F B := by
  intro g b hb
  obtain ⟨psi, hpsi, hs⟩ := hb
  refine ⟨Irr.automorphism (MulAut.conjNormal g) psi, hB g psi hpsi, ?_⟩
  have ht := (C.ordinarySupportedAt_groupEquiv_iff F hSerre
    (MulAut.conjNormal g) b psi).mpr hs
  have he : VirtualFiberProduct.pullbackIrr (MulAut.conjNormal g).symm psi =
      Irr.automorphism (MulAut.conjNormal g) psi := by
    apply Irr.ext
    intro n
    rw [VirtualFiberProduct.pullbackIrr_apply, Irr.automorphism_apply]
  rw [he] at ht
  exact ht

/-- The exact CE basic-set identity for the actual series/block union.
No stability or desired extension/field statement occurs in this input. -/
def CEBasis (B : Set (Irr N)) : Prop :=
  IsBasisOfLattice
    (fun i : Selected B => fun n : PrimeRegularElement (G := N) ell =>
      selectedCharacter i n.val)
    (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
      (C.primeRegularRootLift N) (seriesBlocks N C F B) => psi.val.val)

/-- Construct the detector's actual block-basis record from the cited basis
identity and the original character/series data. -/
def blockBasisAt (H : Subgroup A)
    (hinv : ∀ g : A, ∀ n : N, chi (MulAut.conjNormal g n) = chi n)
    (hSerre : C.SerreLatticeIndependenceInput)
    (hCE : CEBasis N C F (series s)) : BlockBasisAt N H chi ell C where
  ordinary := series s
  blocks := seriesBlocks N C F (series s)
  ordinary_stable := by
    intro g psi hpsi
    exact series_stable N series hpartition perm hperm s chi hchi hinv g.val psi hpsi
  blocks_stable := by
    intro g b hb
    exact seriesBlocks_stable N C F hSerre (series s)
      (series_stable N series hpartition perm hperm s chi hchi hinv) g.val b hb
  basis := hCE
  contains := hchi

include hpartition hperm hchi in
/-- Original rational-parent application: choose one X after deriving every
required stable block-basis record. The precise CE theorem remains a cited
input for each relevant prime, independent of X. -/
theorem exists_same_extension_from_series
    (phi : A) (hsplit : N.IsComplement' (Subgroup.zpowers phi))
    (a m : ℕ) (ho : orderOf phi = 2 ^ a * m) (hm : Odd m)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hB : BrauerRealisationInput (overgroup N phi (2 ^ a)))
    (hrational : chi.field = ⊥)
    (hphi : ∀ n : N, chi (MulAut.conjNormal phi n) = chi n)
    (r : ℕ) (hr : 0 < r)
    (convention : ∀ l : ℕ, l.Prime → GlobalBrauerResidueConvention l)
    (hpublished : ∀ (l : ℕ) (hl : l.Prime), l ≠ 2 → ¬ l ∣ r →
      letI : Fact l.Prime := ⟨hl⟩
      (convention l hl).SerreLatticeIndependenceInput ∧
        (convention l hl).NavarroStableTraceInput N)
    (hCE : ∀ (l : ℕ) (hl : l.Prime), l ≠ 2 → ¬ l ∣ r →
      letI : Fact l.Prime := ⟨hl⟩
      CEBasis N (convention l hl) F (series s)) :
    ∃ X : CharacterExtensions N chi,
      (∀ b : overgroup N phi (2 ^ a), X (b : A) ∈ (⊥ : IntermediateField ℚ ℂ)) ∧
      X.val.field ≤ cyclotomicField (8 * 2 ^ a * r) ∧
      X.val.conductor ∣ 8 * 2 ^ a * r := by
  have hinv := E7RationalParentInvarianceR43.ambient_fixed N phi hsplit chi hphi
  apply E7RationalParentConductorR43.exists_same_extension N phi hsplit
    a m ho hm hA hN hB chi hrational hinv r hr convention hpublished
  intro l hl h2 hnr
  letI : Fact l.Prime := ⟨hl⟩
  exact ⟨blockBasisAt N series hpartition perm hperm s chi hchi
    (convention l hl) F (complement phi m) hinv
    (hpublished l hl h2 hnr).1 (hCE l hl h2 hnr)⟩

end Feit.E7RationalSeriesBasicSetR44
