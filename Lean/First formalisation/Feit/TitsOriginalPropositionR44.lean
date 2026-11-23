import Feit.TitsOriginalAllRowsR44
import Feit.TitsOriginalFixedWitnessR44
import Feit.TitsOriginalMovedWitnessR44

/-! Full ordinary-character conclusion of the current exc:tits.
The ambient is explicitly equivalent to the ORIGINAL character stabilizer;
its normal subgroup is explicitly the original G and its embedding is the
actual conjugation map. The SAME H, theta, X and Y from the retained branch
construction satisfy the extension, supplement, properness and both field
clauses. Thus an action-image-only realization is not used to stand for the
stronger proposition. Table and published local source inputs stay explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TitsOriginalPropositionR44
open TitsOriginalFixedSourceR44 TitsOriginalFixedWitnessR44
open TitsOriginalMovedRowsR44 TitsOriginalMovedWitnessR44 TitsOriginalAllRowsR44
open scoped BigOperators

/-- The manuscript proposition with an explicit identification of its actual A and S. -/
structure OriginalConclusion {G : Type} [Group G]
    (rho : OrdinaryIrreducibleCharacter G) where
  ambient : Type
  [ambientGroup : Group ambient]
  [ambientFinite : Finite ambient]
  inertiaEquiv : ambient ≃* rho.automorphismStabilizer
  normal : Subgroup ambient
  [normal_normal : normal.Normal]
  normalEquiv : normal ≃* G
  original_embedding : ∀ n : normal,
    (inertiaEquiv n.val).val = MulAut.conj (normalEquiv n)
  H : Subgroup ambient
  theta : OrdinaryIrreducibleCharacter (normal ⊓ H : Subgroup ambient)
  X : OrdinaryIrreducibleCharacter ambient
  Y : OrdinaryIrreducibleCharacter H
  upper_restriction : ∀ n : normal, X.character n.val = rho.character (normalEquiv n)
  lower_restriction : ∀ l : (normal ⊓ H : Subgroup ambient),
    Y.character ⟨l.val,l.property.2⟩ = theta.character l
  geometry : MatchedPairGeometry normal H
  upper_field : X.field ≤ theta.field
  lower_field : Y.field ≤ theta.field

attribute [instance] OriginalConclusion.ambientGroup OriginalConclusion.ambientFinite
  OriginalConclusion.normal_normal

private theorem linear_field {E : Type} [Group E] (Y : E →* ℂˣ) :
    (OrdinaryIrreducibleCharacter.ofLinearCharacter Y).field =
      characterField (fun y => (Y y : ℂ)) := by
  unfold OrdinaryIrreducibleCharacter.field
  congr 1
  funext y
  exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character Y y

/-- Actual inner inertia, without replacing the chosen cyclic line. -/
theorem of_moved {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnonabelian : ¬ IsMulCommutative G) (rho : OrdinaryIrreducibleCharacter G)
    (hs : rho.automorphismStabilizer = innerAutomorphisms G)
    (hw : MovedWitness rho) : Nonempty (OriginalConclusion rho) := by
  obtain ⟨H,Y,P,_,hf,hy,_,hl⟩ := hw
  let e : G ≃* rho.automorphismStabilizer :=
    (innerEquiv hnonabelian).trans (MulEquiv.subgroupCongr hs.symm)
  refine ⟨{
    ambient := G
    inertiaEquiv := e
    normal := ⊤
    normalEquiv := Subgroup.topEquiv
    original_embedding := ?_
    H := H
    theta := P.alpha
    X := rho
    Y := OrdinaryIrreducibleCharacter.ofLinearCharacter Y
    upper_restriction := fun _ => rfl
    lower_restriction := ?_
    geometry := P.geometry
    upper_field := hf
    lower_field := ?_
  }⟩
  · intro n
    rfl
  · intro l
    rw [OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
    exact (hl _).symm.trans (P.lower_affords l)
  · rw [linear_field,hy]

/-- Actual full automorphism inertia, retaining the original table extension X. -/
theorem of_fixed {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnonabelian : ¬ IsMulCommutative G) (rho : OrdinaryIrreducibleCharacter G)
    (X : OrdinaryIrreducibleCharacter (MulAut G))
    (hX : ∀ g, X.character (MulAut.conj g) = rho.character g)
    (hw : FixedWitness hnonabelian rho X) : Nonempty (OriginalConclusion rho) := by
  obtain ⟨H,Y,P,_,hf,hy,_,hl⟩ := hw
  have hs : rho.automorphismStabilizer = ⊤ := by
    apply top_unique
    intro a _
    exact extension_invariant rho X hX a
  let e : MulAut G ≃* rho.automorphismStabilizer :=
    (Subgroup.topEquiv : (⊤ : Subgroup (MulAut G)) ≃* MulAut G).symm.trans
      (MulEquiv.subgroupCongr hs.symm)
  have hn (n : innerAutomorphisms G) :
      MulAut.conj ((innerEquiv hnonabelian).symm n) = n.val :=
    congrArg Subtype.val ((innerEquiv hnonabelian).apply_symm_apply n)
  refine ⟨{
    ambient := MulAut G
    inertiaEquiv := e
    normal := innerAutomorphisms G
    normalEquiv := (innerEquiv hnonabelian).symm
    original_embedding := ?_
    H := H
    theta := P.alpha
    X := X
    Y := OrdinaryIrreducibleCharacter.ofLinearCharacter Y
    upper_restriction := ?_
    lower_restriction := ?_
    geometry := P.geometry
    upper_field := hf
    lower_field := ?_
  }⟩
  · intro n
    exact (hn n).symm
  · intro n
    rw [← hn n]
    exact hX _
  · intro l
    rw [OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
    exact (hl _).symm.trans (P.lower_affords l)
  · rw [linear_field,hy]

/-- All 22 original rows satisfy every ordinary extension clause of exc:tits. -/
theorem original_all_twenty_two_proposition
    {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnonabelian : ¬ IsMulCommutative G)
    (hGcard : Nat.card G = 17971200)
    (hindex : (innerAutomorphisms G).index = 2)
    (table : TableSource G)
    (h8 : ∃ x : G, orderOf x = 8) (h12 : ∃ x : G, orderOf x = 12)
    (h13 : ∃ x : G, orderOf x = 13)
    (h4out : ∃ h : MulAut G, h ∉ innerAutomorphisms G ∧ orderOf h = 4)
    (h12out : ∃ h : MulAut G, h ∉ innerAutomorphisms G ∧ orderOf h = 12)
    (houter : ∀ g : MulAut G, g ∉ innerAutomorphisms G → orderOf g ≠ 2)
    (hclasses : ∀ u : innerAutomorphisms G, orderOf u = 2 →
      Nat.card (Subgroup.centralizer ({u} : Set (innerAutomorphisms G))) = 10240 ∨
      Nat.card (Subgroup.centralizer ({u} : Set (innerAutomorphisms G))) = 1536)
    (localSource : GaussianLocalSource G)
    (z : ℂ) (hz : z ^ 13 = 1)
    (hperiod : (2 * (∑ j ∈ ({1,3,4,9,10,12} : Finset ℕ), z ^ j) + 1) ^ 2 = 13)
    (hB : BrauerRealisationInput G) (hBA : BrauerRealisationInput (MulAut G))
    (chi : Irr G) : Nonempty (OriginalConclusion chi.realization) := by
  let i := table.rows.symm chi
  have he : table.rows i = chi := table.rows.apply_symm_apply chi
  suffices h : Nonempty (OriginalConclusion (table.rows i).realization) by
    rw [he] at h
    exact h
  cases hk : rowKind i with
  | moved k =>
    obtain ⟨hs,hw⟩ := original_moved_witness hnonabelian table.rows hindex
      table.outside table.outside_not_inner table.outside_action i k hk
      (table.moved_fields i k hk) h8 h12 h13 z hz hperiod hB
    exact of_moved hnonabelian (table.rows i).realization hs hw
  | rationalFixed =>
    obtain ⟨X,hX,hf⟩ := table.rational_extension i hk
    exact of_fixed hnonabelian (table.rows i).realization X hX
      (original_cyclic_witness hnonabelian hindex (table.rows i).realization X hX
        h4out h12out (Or.inl hf) hBA)
  | cubicFixed =>
    obtain ⟨X,hX,hf⟩ := table.cubic_extension i hk
    exact of_fixed hnonabelian (table.rows i).realization X hX
      (original_cyclic_witness hnonabelian hindex (table.rows i).realization X hX
        h4out h12out (Or.inr hf) hBA)
  | gaussianFixed =>
    obtain ⟨X,hX,hf⟩ := table.gaussian_extension i hk
    exact of_fixed hnonabelian (table.rows i).realization X hX
      (original_gaussian_witness hnonabelian hindex hGcard houter hclasses
        localSource (table.rows i).realization X hX hf hBA)

end Feit.TitsOriginalPropositionR44
