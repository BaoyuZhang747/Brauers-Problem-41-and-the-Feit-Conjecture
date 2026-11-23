import Feit.CarterRankOneRootSubgroupsR19
import Feit.CarterRankOneBruhatCellsR19
import Feit.SL2BruhatCoordinatesR19

/-! Finite Bruhat and torus preimages of a root-matching SL2 homomorphism.
The two root-range equalities suffice for the Borel preimage. Normalizer
membership of the Weyl matrix then gives the torus preimage and its actual
simple Weyl label. Construction of that homomorphism and normalizer
membership from a concrete reductive-group model remains separate. -/
noncomputable section
open scoped Classical MatrixGroups
namespace Feit.CarterRankOneSL2PreimageR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15 CarterRankOneRootSubgroupsR19
open SL2BruhatCoordinatesR19 CoinducedDoubleCosetDecompositionR16

private theorem normalizer_range_image {A H K : Type*} [Group A] [Group H] [Group K]
    (f : A →* H) (ψ : H →* K) (R : Subgroup K)
    (hR : (ψ.comp f).range = R) (g : H)
    (hg : g ∈ Subgroup.normalizer (f.range : Set H)) :
    ψ g ∈ Subgroup.normalizer (R : Set K) := by
  rw [← hR, MonoidHom.range_comp]
  exact f.range.le_normalizer_map ψ ⟨g, hg, rfl⟩

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C) (i : b.support)
  (φ : Matrix.SpecialLinearGroup (Fin 2) k →* G)
  (hupper : (φ.comp upperHom).range = C.rootGroup i.val)
  (hlower : (φ.comp lowerHom).range = C.rootGroup (P.reflectionPerm i.val i.val))

include hupper hlower in
theorem range_eq_generated :
    φ.range = C.generatedRoots (C.rootsIn {i.val}) := by
  rw [generated_rank_one C i.val]
  apply le_antisymm
  · apply image_le_of_upper_lower φ
    · intro x
      apply (show C.rootGroup i.val ≤
        C.rootGroup i.val ⊔ C.rootGroup (P.reflectionPerm i.val i.val) from le_sup_left)
      rw [← hupper]
      exact ⟨Multiplicative.ofAdd x, congrArg φ (upperHom_apply _)⟩
    · intro x
      apply (show C.rootGroup (P.reflectionPerm i.val i.val) ≤
        C.rootGroup i.val ⊔ C.rootGroup (P.reflectionPerm i.val i.val) from le_sup_right)
      rw [← hlower]
      exact ⟨Multiplicative.ofAdd x, rfl⟩
  · apply sup_le
    · rw [← hupper]
      rintro x ⟨y, rfl⟩
      exact ⟨upperHom y, rfl⟩
    · rw [← hlower]
      rintro x ⟨y, rfl⟩
      exact ⟨lowerHom y, rfl⟩

include hupper hlower in
theorem image_mem_levi (g : Matrix.SpecialLinearGroup (Fin 2) k) :
    φ g ∈ C.levi {i.val} := by
  apply (show C.generatedRoots (C.rootsIn {i.val}) ≤ C.levi {i.val} from le_sup_right)
  rw [← range_eq_generated C i φ hupper hlower]
  exact ⟨g, rfl⟩

include hBN hproduct hupper in
theorem upper_image_mem_U (x : k) : φ (upper x) ∈ D.U := by
  have hle : C.rootGroup i.val ≤ D.U := by
    rw [← positiveLeviU_singleton C i, ← positiveLeviU_sup_radical C hBN hproduct {i.val}]
    exact le_sup_left
  apply hle
  rw [← hupper]
  exact ⟨Multiplicative.ofAdd x, congrArg φ (upperHom_apply _)⟩

include hBN hproduct hroot hlower in
theorem lower_image_mem_negativeU (x : k) : φ (lower x) ∈ C.negativeU := by
  have hneg : ¬ b.IsPos (P.reflectionPerm i.val i.val) := by
    intro hp
    exact (CarterGalleryRootCertificatesR14.reflected_self_pos_iff P b i.val).mp hp
      (b.isPos_of_mem_support i.property)
  rw [CarterNegativeLeviR16.negativeU_eq_generated C hBN hproduct hroot]
  apply (show C.rootGroup (P.reflectionPerm i.val i.val) ≤
    C.generatedRoots {a | ¬ b.IsPos a} from
      le_iSup_of_le _ (le_iSup_of_le hneg le_rfl))
  rw [← hlower]
  exact ⟨Multiplicative.ofAdd x, rfl⟩

include hBN pin hproduct hgeo hupper hlower in
theorem diagonal_image_mem_B (t : k) (ht : t ≠ 0) :
    φ (diagonal t ht) ∈ D.B := by
  have hd := diagonal_mem_normalizer_upper_range (k := k) t ht
  have hn : φ (diagonal t ht) ∈
      Subgroup.normalizer (C.rootGroup i.val : Set G) :=
    normalizer_range_image (A := Multiplicative k)
      (H := Matrix.SpecialLinearGroup (Fin 2) k) (K := G)
      (upperHom (k := k)) φ (C.rootGroup i.val) hupper (diagonal t ht) hd
  have hg : φ (diagonal t ht) ∈ C.levi {i.val} :=
    image_mem_levi C i φ hupper hlower _
  exact mem_B_of_mem_levi_normalizes_root C hBN pin hproduct hgeo i
    (φ (diagonal t ht)) hg hn

include hBN pin hproduct hroot hupper hlower in
theorem weyl_image_not_mem_B : φ weyl ∉ D.B := by
  intro hw
  have hn : φ weyl ∈ Subgroup.normalizer (D.U : Set G) :=
    ((Subgroup.normal_subgroupOf_iff_le_normalizer hBN.U_le_B).mp hBN.U_normal) hw
  have hlU (x : k) : φ (lower x) ∈ D.U := by
    have h := (Subgroup.mem_normalizer_iff.mp hn (φ (upper (-x)))).mp
      (upper_image_mem_U C hBN hproduct i φ hupper (-x))
    have he : φ weyl * φ (upper (-x)) * (φ weyl)⁻¹ = φ (lower x) := by
      rw [← map_inv, ← map_mul, ← map_mul, weyl_upper_conjugate, neg_neg]
    rwa [he] at h
  have hbot : C.rootGroup (P.reflectionPerm i.val i.val) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [← hlower] at hx
    obtain ⟨y, rfl⟩ := hx
    have hU := hlU (Multiplicative.toAdd y)
    have hneg := lower_image_mem_negativeU C hBN hproduct hroot i φ hlower
      (Multiplicative.toAdd y)
    have hh : φ (lower (Multiplicative.toAdd y)) ∈ D.U ⊓ C.negativeU := ⟨hU, hneg⟩
    rwa [CarterUnipotentNormalizerR16.U_inf_negativeU C pin hproduct] at hh
  have hc : Fintype.card k = 1 := by
    rw [← pin.rootGroup_card (P.reflectionPerm i.val i.val), hbot]
    exact Subgroup.card_bot
  exact (ne_of_gt Fintype.one_lt_card) hc

include hBN pin hproduct hroot hupper hlower in
theorem weyl_image_mem_cell :
    φ weyl ∈ C.doubleCoset (C.representative (C.coxeter.simple i)) := by
  have hP : φ weyl ∈ C.parabolic b {i.val} :=
    (show C.levi {i.val} ≤ C.parabolic b {i.val} from le_sup_left)
      (image_mem_levi C i φ hupper hlower _)
  have hc := CarterRankOneBruhatCellsR19.two_cells C hBN hproduct hroot i ⟨φ weyl, hP⟩
  exact hc.resolve_left (weyl_image_not_mem_B C hBN pin hproduct hroot i φ hupper hlower)

include hBN pin hproduct hroot hgeo hupper hlower in
theorem image_mem_B_iff (g : Matrix.SpecialLinearGroup (Fin 2) k) :
    φ g ∈ D.B ↔ g 1 0 = 0 := by
  constructor
  · intro hg
    by_contra hc
    obtain ⟨a, d, had⟩ := weyl_image_mem_cell C hBN pin hproduct hroot i φ hupper hlower
    have hcell : φ g ∈ C.doubleCoset (C.representative (C.coxeter.simple i)) := by
      refine ⟨⟨φ (upper (g 0 0 / g 1 0)) * φ (diagonal (g 1 0)⁻¹
        (inv_ne_zero hc)) * (a : G), ?_⟩,
        ⟨(d : G) * φ (upper (g 1 1 / g 1 0)), ?_⟩, ?_⟩
      · exact D.B.mul_mem (D.B.mul_mem
          (hBN.U_le_B (upper_image_mem_U C hBN hproduct i φ hupper _))
          (diagonal_image_mem_B C hBN pin hproduct hgeo i φ hupper hlower _ _)) a.property
      · exact D.B.mul_mem d.property
          (hBN.U_le_B (upper_image_mem_U C hBN hproduct i φ hupper _))
      · change φ g =
          (φ (upper (g 0 0 / g 1 0)) * φ (diagonal (g 1 0)⁻¹ (inv_ne_zero hc)) *
            (a : G)) * C.representative (C.coxeter.simple i) *
            ((d : G) * φ (upper (g 1 1 / g 1 0)))
        calc
          φ g = φ (upper (g 0 0 / g 1 0) * diagonal (g 1 0)⁻¹ (inv_ne_zero hc) *
              weyl * upper (g 1 1 / g 1 0)) :=
            congrArg φ (big_cell_decomposition g hc)
          _ = _ := by
            rw [map_mul, map_mul, map_mul, had]
            simp only [mul_assoc]
    exact Set.disjoint_left.mp (CarterRankOneBruhatCellsR19.disjoint_cells C hBN i) hg hcell
  · intro hc
    rw [upper_decomposition g hc, map_mul]
    exact D.B.mul_mem
      (diagonal_image_mem_B C hBN pin hproduct hgeo i φ hupper hlower _ _)
      (hBN.U_le_B (upper_image_mem_U C hBN hproduct i φ hupper _))

include hBN pin hproduct hroot hupper hlower in
theorem weyl_quotient (hN : φ weyl ∈ D.N) :
    QuotientGroup.mk' (D.B.subgroupOf D.N) ⟨φ weyl, hN⟩ = C.coxeter.simple i := by
  apply CarterBruhatSeparationR17.representative_cell_injective C hBN
  exact (CarterBruhatSeparationR17.cell_lift C ⟨φ weyl, hN⟩ _ rfl).symm.trans
    ((cell_eq_iff D.B _ _).mpr
      (weyl_image_mem_cell C hBN pin hproduct hroot i φ hupper hlower))

include hBN pin hproduct hroot hgeo hupper hlower in
theorem diagonal_of_image_mem_torus (hN : φ weyl ∈ D.N)
    (g : Matrix.SpecialLinearGroup (Fin 2) k) (hg : φ g ∈ D.T) :
    ∃ t : k, ∃ ht : t ≠ 0, g = diagonal t ht := by
  have h10 := (image_mem_B_iff C hBN pin hproduct hroot hgeo i φ hupper hlower g).mp hg.1
  have hT : φ weyl * φ g * (φ weyl)⁻¹ ∈ D.T :=
    (Subgroup.mem_normalizer_iff.mp (CarterMovingRootGroupsR15.normalizer_torus
      (D := D) hN) (φ g)).mp hg
  have hb : φ weyl * φ g * (φ weyl)⁻¹ ∈ D.B := hT.1
  have hB : φ (weyl * g * weyl⁻¹) ∈ D.B := by
    simpa only [map_mul, map_inv] using hb
  have h01 := (image_mem_B_iff C hBN pin hproduct hroot hgeo i φ hupper hlower _).mp hB
  rw [weyl_conjugate_lower_left] at h01
  exact ⟨g 0 0, upper_left_ne_zero g h10,
    eq_diag_of_offdiag_zero g (neg_eq_zero.mp h01) h10⟩

include hBN pin hproduct hroot hgeo hupper hlower in
theorem weyl_image_inverts (hN : φ weyl ∈ D.N) (t : G)
    (ht : t ∈ D.T) (hgen : t ∈ C.generatedRoots (C.rootsIn {i.val})) :
    (φ weyl)⁻¹ * t * φ weyl = t⁻¹ := by
  rw [← range_eq_generated C i φ hupper hlower] at hgen
  obtain ⟨g, rfl⟩ := hgen
  obtain ⟨a, ha, rfl⟩ :=
    diagonal_of_image_mem_torus C hBN pin hproduct hroot hgeo i φ hupper hlower hN g ht
  have hf : φ weyl * φ (diagonal a ha) * (φ weyl)⁻¹ =
      (φ (diagonal a ha))⁻¹ := by
    simpa only [map_mul, map_inv] using congrArg φ (weyl_diagonal_inverse a ha)
  have hi : φ weyl * (φ (diagonal a ha))⁻¹ * (φ weyl)⁻¹ =
      φ (diagonal a ha) := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg (fun x : G => x⁻¹) hf
  calc
    (φ weyl)⁻¹ * φ (diagonal a ha) * φ weyl =
        (φ weyl)⁻¹ *
          (φ weyl * (φ (diagonal a ha))⁻¹ * (φ weyl)⁻¹) * φ weyl := by rw [hi]
    _ = (φ (diagonal a ha))⁻¹ := by
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

include hBN pin hproduct hroot hgeo hupper hlower in
theorem representative_inverts (hN : φ weyl ∈ D.N) (t : G)
    (ht : t ∈ D.T) (hgen : t ∈ C.generatedRoots (C.rootsIn {i.val})) :
    (C.representative (C.coxeter.simple i))⁻¹ * t *
        C.representative (C.coxeter.simple i) = t⁻¹ := by
  have hinv := weyl_image_inverts C hBN pin hproduct hroot hgeo i φ hupper hlower hN t ht hgen
  obtain ⟨s, hs⟩ := CarterRepresentativeDefectR15.exists_torus_factor C ⟨φ weyl, hN⟩
    (C.coxeter.simple i) (weyl_quotient C hBN pin hproduct hroot i φ hupper hlower hN)
  change φ weyl = C.representative (C.coxeter.simple i) * (s : G) at hs
  have hcomm : (s : G) * t⁻¹ = t⁻¹ * (s : G) :=
    congrArg Subtype.val (hBN.torus_abelian s ⟨t⁻¹, D.T.inv_mem ht⟩)
  calc
    (C.representative (C.coxeter.simple i))⁻¹ * t *
        C.representative (C.coxeter.simple i) =
        (s : G) * ((φ weyl)⁻¹ * t * φ weyl) * (s : G)⁻¹ := by
      rw [hs]
      simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
        mul_inv_cancel, mul_one]
    _ = (s : G) * t⁻¹ * (s : G)⁻¹ := by rw [hinv]
    _ = t⁻¹ := by rw [hcomm]; simp only [mul_assoc, mul_inv_cancel, mul_one]

end Feit.CarterRankOneSL2PreimageR19
