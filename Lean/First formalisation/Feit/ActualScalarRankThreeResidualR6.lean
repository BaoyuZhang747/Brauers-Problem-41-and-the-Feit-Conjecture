import Feit.ActualScalarRankThreeLabelsR6
import Feit.ThreePointScalarStabilizerR6
import Feit.ActualScalarStaircaseResidualR6

/-! The rank-three residual case in the actual full scalar-orbit quotient.
The non-one-orbit hypothesis is kept distinct from geometric quasi-isolation.
For every genuine corrected graph action a literal exchanged pair is derived;
existence of that action or of a rational proper Levi is not asserted. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ActualScalarRankThreeResidualR6
open StaircaseYoungDiagramsR2 StaircaseDimensionR3
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelGraphOrbitQuotientR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _

theorem three_points_of_not_one_orbit (lam : ScalarLabels L phi d 3)
    (hstairs : ∀o,∃a,lam.val o=staircase a)
    (hnot : ¬∃c,c∈support (weight L phi d 3 lam) ∧
      ∀x∈support (weight L phi d 3 lam),c⁻¹*x∈stabilizer (weight L phi d 3 lam)) :
    ∃a b c:Lˣ,a≠b ∧ a≠c ∧ b≠c ∧ ∀x,
      pointLabel L phi d 3 lam x=if x=a ∨ x=b ∨ x=c then staircase 1 else ⊥ := by
  rcases ActualScalarRankThreeLabelsR6.point_profiles L phi d lam hstairs with ⟨c,hc⟩|hthree
  · exfalso
    apply hnot
    refine ⟨c,?_,fun x hx => ?_⟩
    · change (pointLabel L phi d 3 lam c).card≠0
      rw [hc]
      norm_num [staircase_card_eq]
    · have hxc : x=c := by
        by_contra hxc
        apply hx
        change (pointLabel L phi d 3 lam x).card=0
        rw [hc,if_neg hxc]
        rfl
      simp [hxc]
  · exact hthree

theorem stabilizer_trivial (lam : ScalarLabels L phi d 3)
    (hstairs : ∀o,∃a,lam.val o=staircase a)
    (hnot : ¬∃c,c∈support (weight L phi d 3 lam) ∧
      ∀x∈support (weight L phi d 3 lam),c⁻¹*x∈stabilizer (weight L phi d 3 lam)) :
    stabilizer (weight L phi d 3 lam)=⊥ := by
  obtain ⟨a,b,c,hab,hac,hbc,hp⟩ := three_points_of_not_one_orbit L phi d lam hstairs hnot
  apply ThreePointScalarStabilizerR6.stabilizer_eq_bot_of_not_one_orbit
    (weight L phi d 3 lam) a b c hab hac hbc _ hnot
  intro x
  change (pointLabel L phi d 3 lam x).card≠0 ↔ _
  rw [hp]
  by_cases hx : x=a ∨ x=b ∨ x=c
  · simp [hx,staircase_card_eq]
  · simp [hx]

theorem support_and_quotient_card (lam : ScalarLabels L phi d 3)
    (hstairs : ∀o,∃a,lam.val o=staircase a)
    (hnot : ¬∃c,c∈support (weight L phi d 3 lam) ∧
      ∀x∈support (weight L phi d 3 lam),c⁻¹*x∈stabilizer (weight L phi d 3 lam)) :
    Nat.card (support (weight L phi d 3 lam))=3 ∧ Nat.card (Orbit L phi d 3 lam)=3 := by
  obtain ⟨a,b,c,hab,hac,hbc,hp⟩ := three_points_of_not_one_orbit L phi d lam hstairs hnot
  have hw (x : Lˣ) : weight L phi d 3 lam x≤1 := by
    unfold weight
    rw [hp]
    split_ifs
    · norm_num [staircase_card_eq]
    · change 0≤1
      omega
  have hinj : Function.Injective (eigenvalue L phi d 3 lam) := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have hxy : x=y := Subtype.ext he
    subst y
    apply congrArg (Sigma.mk x)
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have hh := hw x.val
    omega
  have hs (i : Index L phi d 3 lam) : eigenvalue L phi d 3 lam i∈support (weight L phi d 3 lam) :=
    Nat.ne_of_gt (Nat.zero_lt_of_lt i.2.isLt)
  let es : Index L phi d 3 lam ≃ support (weight L phi d 3 lam) := Equiv.ofBijective
    (fun i => ⟨eigenvalue L phi d 3 lam i,hs i⟩)
      ⟨fun _ _ he => hinj (congrArg (fun x : support (weight L phi d 3 lam) => x.val) he),by
      intro x
      obtain ⟨i,hi⟩ := ScalarLabelGraphProperR6.supported_index L phi d 3 lam x.val x.property
      exact ⟨i,Subtype.ext hi⟩⟩
  have ho : Function.Injective (orbitClass L phi d 3 lam) := by
    intro i j he
    have hh := (orbitClass_eq_iff L phi d 3 lam i j).mp he
    rw [stabilizer_trivial L phi d lam hstairs hnot,Subgroup.mem_bot] at hh
    exact hinj (inv_mul_eq_one.mp hh)
  let eo := Equiv.ofBijective (orbitClass L phi d 3 lam)
    ⟨ho,orbitClass_surjective L phi d 3 lam⟩
  have hi : Nat.card (Index L phi d 3 lam)=3 := by
    rw [Nat.card_eq_fintype_card,index_card]
  exact ⟨(Nat.card_congr es).symm.trans hi,(Nat.card_congr eo).symm.trans hi⟩

theorem stabilizer_card_one_or_three (lam : ScalarLabels L phi d 3)
    (hstairs : ∀o,∃a,lam.val o=staircase a) :
    Nat.card (stabilizer (weight L phi d 3 lam))=1 ∨
      Nat.card (stabilizer (weight L phi d 3 lam))=3 := by
  by_cases ho : ∃c,c∈support (weight L phi d 3 lam) ∧
      ∀x∈support (weight L phi d 3 lam),c⁻¹*x∈stabilizer (weight L phi d 3 lam)
  · obtain ⟨c,hc,ho⟩ := ho
    obtain ⟨a,ha,hp,hstable,hrank⟩ :=
      ActualScalarStaircaseClassificationR6.uniform_classification L phi d 3 lam
        (by omega) hstairs c hc ho
    rcases ActualScalarStaircaseDichotomyR6.uniform_rank_three
      (stabilizer_order_pos L phi d 3 lam (by omega)) ha hrank.symm with hk|hk
    · exact Or.inr hk.1
    · exact Or.inl hk.1
  · left
    rw [stabilizer_trivial L phi d lam hstairs ho]
    exact Nat.card_unique

theorem stabilizer_card_dvd_three (lam : ScalarLabels L phi d 3)
    (hstairs : ∀o,∃a,lam.val o=staircase a) :
    Nat.card (stabilizer (weight L phi d 3 lam))∣3 := by
  rcases stabilizer_card_one_or_three L phi d lam hstairs with h|h
  · rw [h]
    exact one_dvd 3
  · rw [h]

theorem graph_exchanges_pair (lam : ScalarLabels L phi d 3)
    (hstairs : ∀o,∃a,lam.val o=staircase a)
    (hnot : ¬∃c,c∈support (weight L phi d 3 lam) ∧
      ∀x∈support (weight L phi d 3 lam),c⁻¹*x∈stabilizer (weight L phi d 3 lam))
    (z : Lˣ) (hgraph : ∀x:Lˣ,weight L phi d 3 lam (z*x⁻¹)=weight L phi d 3 lam x) :
    ∃c:Lˣ,c∈support (weight L phi d 3 lam) ∧
      c⁻¹*(z*c⁻¹)∉stabilizer (weight L phi d 3 lam) ∧
      ∃y:Orbit L phi d 3 lam,graph L phi d 3 lam z hgraph y≠y ∧
        graph L phi d 3 lam z hgraph (graph L phi d 3 lam z hgraph y)=y ∧
        GeneralLinearWeightCentralizerR6.centralizer (Index L phi d 3 lam)
          (ScalarLabelGraphCocharacterR6.sourceWeights L phi d 3 lam z c) L≠⊤ := by
  rcases ActualScalarStaircaseResidualR6.residual_alternatives L phi d 3 lam
      (by omega) hstairs z hgraph with h|h|h
  · obtain ⟨c,hc,horbit,_⟩ := h
    exact False.elim (hnot ⟨c,hc,horbit⟩)
  · exact h
  · obtain ⟨c,e,hc,he,hne,hfixed,c0,a,b,hb,hba,hp,hstable,hrank⟩ := h
    exact False.elim (ActualScalarRankThreeLabelsR6.unequal_impossible L phi d lam a b hb hba hrank)

end Feit.ActualScalarRankThreeResidualR6
