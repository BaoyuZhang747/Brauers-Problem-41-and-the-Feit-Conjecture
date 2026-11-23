import Feit.TitsOriginalActionRealizationR37
import Feit.TitsFixedCyclicOriginalR37
import Feit.TitsFixedLocalOriginalR37

/-! Original fixed Tits rows on the actual nonsplit full automorphism group.
The inner-group character is the pullback of the SAME original rho. Its
extension trace and full automorphism invariance are derived from the actual
table extension X. Existing rational/cubic and Gaussian constructions are
applied to that character and returned to the unchanged rho. No desired
matched relation, full stabilizer equality or split complement is a source.
The public cyclic endpoint retains its K1-or-K3 conclusion; no branch-specific
field identity is inferred from that disjunction. -/
noncomputable section
set_option Elab.async false
namespace Feit.TitsOriginalFixedSourceR44

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
  (hnonabelian : ¬ IsMulCommutative G)

noncomputable def innerEquiv : G ≃* innerAutomorphisms G :=
  MulEquiv.ofBijective (MulAut.conj : G →* MulAut G).rangeRestrict
    ⟨fun _ _ h => (TitsAutomorphismGeometryR37.center_and_inner_centralizer
      G hnonabelian).2.1 (congrArg Subtype.val h),
      (MulAut.conj : G →* MulAut G).rangeRestrict_surjective⟩

@[simp] theorem innerEquiv_val (g : G) :
    (innerEquiv hnonabelian g).val = MulAut.conj g := rfl

include hnonabelian in
theorem inner_nonabelian : ¬ IsMulCommutative (innerAutomorphisms G) := by
  intro h
  apply hnonabelian
  apply IsMulCommutative.of_comm
  intro x y
  apply (innerEquiv hnonabelian).injective
  simpa only [map_mul] using isMulCommutative_iff.mp h
    (innerEquiv hnonabelian x) (innerEquiv hnonabelian y)

noncomputable def innerCharacter (rho : OrdinaryIrreducibleCharacter G) :
    OrdinaryIrreducibleCharacter (innerAutomorphisms G) :=
  rho.pullbackOfEquiv (innerEquiv hnonabelian).symm

theorem extension_on_inner (rho : OrdinaryIrreducibleCharacter G)
    (X : OrdinaryIrreducibleCharacter (MulAut G))
    (hX : ∀ g, X.character (MulAut.conj g) = rho.character g)
    (n : innerAutomorphisms G) :
    X.character n.val = (innerCharacter hnonabelian rho).character n := by
  obtain ⟨g,rfl⟩ := (innerEquiv hnonabelian).surjective n
  simpa [innerCharacter, OrdinaryIrreducibleCharacter.pullbackOfEquiv] using hX g

/-- The actual extension trace forces invariance; no fixed-row property is assumed. -/
theorem extension_invariant (rho : OrdinaryIrreducibleCharacter G)
    (X : OrdinaryIrreducibleCharacter (MulAut G))
    (hX : ∀ g, X.character (MulAut.conj g) = rho.character g)
    (a : MulAut G) (g : G) : rho.character (a g) = rho.character g := by
  rw [← hX, ← hX]
  have he : MulAut.conj (a g) = a * MulAut.conj g * a⁻¹ := by
    ext x
    simp [MulAut.conj_apply, map_mul, map_inv]
  rw [he]
  exact X.character_conj (MulAut.conj g) a

include hnonabelian in
/-- The actual seven rational/cubic fixed rows give the full-stabilizer relation. -/
theorem original_cyclic_fixed_relation
    (hindex : (innerAutomorphisms G).index = 2)
    (rho : OrdinaryIrreducibleCharacter G) (X : OrdinaryIrreducibleCharacter (MulAut G))
    (hX : ∀ g, X.character (MulAut.conj g) = rho.character g)
    (h4 : ∃ h : MulAut G, h ∉ innerAutomorphisms G ∧ orderOf h = 4)
    (h12 : ∃ h : MulAut G, h ∉ innerAutomorphisms G ∧ orderOf h = 12)
    (hfields : X.field = ⊥ ∨
      ∃ a : ℂ, a ^ 2 = -3 ∧ X.field = IntermediateField.adjoin ℚ {a})
    (hB : BrauerRealisationInput (MulAut G)) :
    ∃ D : CyclotomicMatchedPairRealization G rho rho.automorphismStabilizer,
      D.ambient = MulAut G ∧ D.pair.lowerDimension = 1 ∧
      (D.pair.alpha.field = cyclotomicField 1 ∨ D.pair.alpha.field = cyclotomicField 3) := by
  have hc := (TitsAutomorphismGeometryR37.center_and_inner_centralizer G hnonabelian).2.2
  obtain ⟨H,Y,P,hfield,hd,_,hu,_⟩ :=
    TitsFixedCyclicOriginalR37.exists_from_rational_or_cubic_table_field
      (innerAutomorphisms G) hindex (inner_nonabelian hnonabelian) hc
      (innerCharacter hnonabelian rho) X (extension_on_inner hnonabelian rho X hX)
      h4 h12 hfields hB
  obtain ⟨a,ha,_⟩ := h4
  obtain ⟨D,hambient,_,_,_,_,hDfield,hDdim⟩ :=
    TitsOriginalActionRealizationR37.exists_same_original_realization hnonabelian rho
      hindex a ha (extension_invariant rho X hX a) H
      (innerCharacter hnonabelian rho) X hX P hu
  exact ⟨D,hambient,hDdim.trans hd,by simpa only [hDfield] using hfield⟩

/-- The published Gaussian local subgroup data, before any line or pair exists. -/
structure GaussianLocalSource (G : Type) [Group G] where
  N : Type
  K : Type
  [Ngroup : CommGroup N]
  [Nfinite : Finite N]
  [Kgroup : Group K]
  [Kfinite : Finite K]
  [Kcyclic : IsCyclic K]
  H : Subgroup (MulAut G)
  z : MulAut G
  z_order : orderOf z = 2
  centralizer : H = Subgroup.centralizer ({z} : Set (MulAut G))
  H_card : Nat.card H = 20480
  Q : Subgroup H
  [Qnormal : Q.Normal]
  Q_core : Q = NormalPCoreR6.pCore 2 H
  Q_card : Nat.card Q = 1024
  phi : K →* MulAut N
  faithful : Function.Injective phi
  N_card : Nat.card N = 5
  K_card : Nat.card K = 4
  quotient : H ⧸ Q ≃* SemidirectProduct N K phi
  class_data : Nat.card ((innerAutomorphisms G).subgroupOf H) = 10240 →
    ∃ f : (innerAutomorphisms G).subgroupOf H →* SemidirectProduct N K phi,
      Function.Surjective f ∧ IsPGroup 2 f.ker ∧ Nat.card f.ker = 512

attribute [instance] GaussianLocalSource.Ngroup GaussianLocalSource.Nfinite
  GaussianLocalSource.Kgroup GaussianLocalSource.Kfinite GaussianLocalSource.Kcyclic
  GaussianLocalSource.Qnormal

include hnonabelian in
/-- The five Gaussian fixed rows use the same actual involution centralizer. -/
theorem original_gaussian_fixed_relation
    (hindex : (innerAutomorphisms G).index = 2) (hGcard : Nat.card G = 17971200)
    (houter : ∀ g : MulAut G, g ∉ innerAutomorphisms G → orderOf g ≠ 2)
    (hclasses : ∀ u : innerAutomorphisms G, orderOf u = 2 →
      Nat.card (Subgroup.centralizer ({u} : Set (innerAutomorphisms G))) = 10240 ∨
      Nat.card (Subgroup.centralizer ({u} : Set (innerAutomorphisms G))) = 1536)
    (d : GaussianLocalSource G)
    (rho : OrdinaryIrreducibleCharacter G) (X : OrdinaryIrreducibleCharacter (MulAut G))
    (hX : ∀ g, X.character (MulAut.conj g) = rho.character g)
    (hfield : X.field = IntermediateField.adjoin ℚ {Complex.I})
    (h4 : ∃ h : MulAut G, h ∉ innerAutomorphisms G ∧ orderOf h = 4)
    (hB : BrauerRealisationInput (MulAut G)) :
    ∃ D : CyclotomicMatchedPairRealization G rho rho.automorphismStabilizer,
      D.ambient = MulAut G ∧ HEq D.lower d.H ∧
      D.pair.lowerDimension = 1 ∧ D.pair.alpha.field = cyclotomicField 4 := by
  have hTcard : Nat.card (innerAutomorphisms G) = 17971200 :=
    (Nat.card_congr (innerEquiv hnonabelian).toEquiv).symm.trans hGcard
  have hc := (TitsAutomorphismGeometryR37.center_and_inner_centralizer G hnonabelian).2.2
  obtain ⟨Y,P,hPfield,hd,_,hu,_⟩ := TitsFixedLocalOriginalR37.exists_same_local_pair
    (innerAutomorphisms G) d.H hindex hTcard houter hclasses d.z d.z_order
    d.centralizer d.H_card d.Q d.Q_core d.Q_card d.phi d.faithful d.N_card d.K_card
    d.quotient d.class_data (innerCharacter hnonabelian rho) X
    (extension_on_inner hnonabelian rho X hX) hc hfield hB
  obtain ⟨a,ha,_⟩ := h4
  obtain ⟨D,hambient,_,hlower,_,_,hDfield,hDdim⟩ :=
    TitsOriginalActionRealizationR37.exists_same_original_realization hnonabelian rho
      hindex a ha (extension_invariant rho X hX a) d.H
      (innerCharacter hnonabelian rho) X hX P hu
  exact ⟨D,hambient,hlower,hDdim.trans hd,hDfield.trans hPfield⟩

end Feit.TitsOriginalFixedSourceR44
