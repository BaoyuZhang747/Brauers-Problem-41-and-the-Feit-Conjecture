import Feit.CarterMovingRootGroupsR15
import Feit.CarterOriginalAveragesR15

/-! The original torus normalizes the actual Carter subgroups. Consequently
the G2 factorization applies to every lift of the same Weyl element, including
literal prefix products and inverse representatives. No section law or raw
operator composition is a new premise. -/
noncomputable section
open scoped Classical
namespace Feit.CarterLiftAveragesR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRootGroupsR15 RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)

include hBN in
theorem torus_le_normalizer_rootGroup (a : I) :
    D.T ≤ Subgroup.normalizer (C.rootGroup a) :=
  torus_le_normalizer_conjugate C (C.simpleRootGroup (C.rootTransporter a).2)
    (torus_le_normalizer_simple C hBN (C.rootTransporter a).2)
    (C.representative (C.rootTransporter a).1) (C.lift (C.rootTransporter a).1).property

include hBN in
theorem torus_conjugate_generatedRoots (t : D.T) (A : Set I) :
    C.conjugate (t : G) (C.generatedRoots A) = C.generatedRoots A := by
  change (⨆ a ∈ A, C.rootGroup a).map (MulAut.conj (t : G)).toMonoidHom =
    ⨆ a ∈ A, C.rootGroup a
  simp only [Subgroup.map_iSup]
  have he (a : I) : (C.rootGroup a).map (MulAut.conj (t : G)).toMonoidHom =
      C.rootGroup a := Subgroup.mem_normalizer_iff_map_conj_eq.mp
        (torus_le_normalizer_rootGroup C hBN a t.property)
  simp only [he]

include hBN in
theorem torus_le_normalizer_radical (base : P.Base) (J : Finset I) :
    D.T ≤ Subgroup.normalizer (C.radical base J) := by
  intro t ht
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  exact torus_conjugate_generatedRoots C hBN ⟨t, ht⟩
    {a | base.IsPos a ∧ a ∉ C.rootsIn J}

include hBN in
theorem torus_le_normalizer_inversionU (w : D.W) :
    D.T ≤ Subgroup.normalizer (C.inversionU w) := by
  have hU := torus_le_normalizer_U C hBN
  have hc := torus_le_normalizer_conjugate C D.U hU
    (C.representative C.longest * C.representative w)⁻¹
    (D.N.inv_mem (D.N.mul_mem (C.lift C.longest).property (C.lift w).property))
  exact (le_inf hU hc).trans Subgroup.inf_normalizer_le_normalizer_inf

include hBN in
theorem torus_le_normalizer_reducedU (J : Finset I) (w : D.W) :
    D.T ≤ Subgroup.normalizer (C.reducedU J w) :=
  (le_inf (torus_le_normalizer_radical C hBN b J)
    (torus_le_normalizer_inversionU C hBN w⁻¹)).trans
      Subgroup.inf_normalizer_le_normalizer_inf

theorem conjugate_lift (H : Subgroup G) (hH : D.T ≤ Subgroup.normalizer H)
    (a : D.N) (w : D.W)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) :
    C.conjugate (a : G) H = C.conjugate (C.representative w) H := by
  obtain ⟨t, ht⟩ := CarterRepresentativeDefectR15.exists_torus_factor C a w ha
  rw [ht, conjugate_mul]
  have he : C.conjugate (t : G) H = H :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hH t.property)
  rw [he]

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

include hBN in
theorem reduced_comp_lift (hG2 : AdditiveRootProduct C)
    (J K M : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (hM : M ⊆ b.support) (w v : D.W)
    (hv : C.imageSimple v J = K) (hw : C.imageSimple w K = M)
    (hlen : C.coxeter.length (w * v) = C.coxeter.length w + C.coxeter.length v)
    (a : D.N) (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) (m : G) :
    (theta (K := k) (M := V) (C.reducedU M w) (a : G)).comp
      (theta (C.reducedU K v) m) = theta (C.reducedU M (w * v)) ((a : G) * m) := by
  obtain ⟨hB, hA, hdis, hprod⟩ := hG2 J K M hJ hK hM w v hv hw hlen
  have he : (C.reducedU K v).map (MulAut.conj (a : G)).toMonoidHom =
      C.conjugate (C.representative w) (C.reducedU K v) :=
    conjugate_lift C (C.reducedU K v) (torus_le_normalizer_reducedU C hBN K v) a w ha
  apply theta_comp (C.reducedU M w) (C.reducedU K v) (C.reducedU M (w * v))
    (a : G) m hA
  · rw [he]
    exact hB
  · rw [he]
    exact hdis
  · rw [he]
    exact hprod

end Feit.CarterLiftAveragesR15
