import Feit.E7A1D6OriginalWallCoordinatesR58
import Feit.CarterSubsystemLongestConstructionR15
import Feit.RootBaseQuotientFunctionalR17

/-! The explicit original E7 words are the SAME actual longest choices.
Only the original root/coroot coordinate dictionary and compatible base
subsets are supplied. Reversal, longest equality, and all-vector wall actions
are derived. Actual original-model interpretation remains separate. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.E7A1D6OriginalLongestWallsR58
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
  CarterLongestConjugationR15 RootBaseSpanSignsR15
  E7OrderSixLattice E7A1D6OriginalRelativeQuotientR58
  E7A1D6OriginalRelativeSixPointR58 E7A1D6OriginalWallCoordinatesR58

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

private theorem reverses_of_negative_simple (base : P.Base)
    (K : Finset I) (hK : K ⊆ base.support) (u : D.W)
    (hneg : ∀ i ∈ K, ∃ j ∈ base.support,
      (C.rootWeyl u) • P.root i = -P.root j) :
    ∀ a ∈ C.rootsIn K, base.IsPos a → ¬ base.IsPos (C.act u a) := by
  obtain ⟨f, hf⟩ := RootBaseQuotientFunctionalR17.exists_positive_quotient_functional
    base ∅ (by simp)
  let S := Submodule.span ℚ (P.root '' ((∅ : Finset I) : Set I))
  let g : X →ₗ[ℚ] ℚ := f.comp S.mkQ
  have hg (a : I) (ha : base.IsPos a) : 0 < g (P.root a) := by
    exact hf a ha (by simpa using P.ne_zero a)
  intro a ha hp hpa
  obtain ⟨c, hc, hcp, _⟩ := exists_signed_expansion base a
  let L := P.weylGroupRootRep (C.rootWeyl u)
  have hact (i : I) : L (P.root i) = P.root (C.act u i) :=
    P.weylGroup_apply_root (C.rootWeyl u) i
  have hnonpos : g (L (P.root a)) ≤ 0 := by
    rw [hc, map_sum, map_sum]
    apply Finset.sum_nonpos
    intro i hi
    by_cases hiK : i ∈ K
    · obtain ⟨j, hj, hij⟩ := hneg i hiK
      rw [map_smul, map_smul]
      change c i * g ((C.rootWeyl u) • P.root i) ≤ 0
      rw [hij, map_neg]
      exact mul_nonpos_of_nonneg_of_nonpos (hcp hp i)
        (neg_nonpos.mpr (hg j (base.isPos_of_mem_support hj)).le)
    · have hz : c i = 0 := coefficient_zero_off_span base K hK c
        (by rw [← hc]; exact ha) i hi hiK
      simp [hz]
  rw [hact] at hnonpos
  exact (not_lt_of_ge hnonpos) (hg _ hpa)

private theorem equals_longest_of_negative_simple (longest : SubsystemLongestChoices C)
    (base : P.Base) (K : Finset I) (hK : K ⊆ base.support) (u : D.W)
    (hu : u ∈ subsystem C K)
    (hneg : ∀ i ∈ K, ∃ j ∈ base.support,
      (C.rootWeyl u) • P.root i = -P.root j) :
    u = longest.value base K := by
  obtain ⟨z, hz⟩ := CarterBaseTransitivityR15.exists_movedBase C base
  exact CarterMovedBaseLongestUniquenessR15.reverser_unique C base z hz K hK
    u (longest.value base K) hu (longest.in_subgroup base K hK)
    (reverses_of_negative_simple C base K hK u hneg) (longest.reverses base K hK)

private def rootReflection (a : I) : D.W :=
  C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)

private theorem rootReflection_mem (K : Finset I) (a : I) (ha : a ∈ K) :
    rootReflection C a ∈ subsystem C K :=
  Subgroup.subset_closure ⟨a, ha, rfl⟩

private theorem rootReflection_apply (a : I) (x : X) :
    (C.rootWeyl (rootReflection C a)) • x = P.reflection a x := by
  simp [rootReflection]

/-- The actual four-node word in the SAME normalizer quotient. -/
def originalD4Word (simple : Fin 7 → I) : D.W :=
  (rootReflection C (simple 1) * rootReflection C (simple 2) *
    rootReflection C (simple 3) * rootReflection C (simple 4)) ^ 3

/-- The actual five-node word, with the original fork order retained. -/
def originalD5Word (simple : Fin 7 → I) : D.W :=
  (rootReflection C (simple 1) * rootReflection C (simple 2) *
    rootReflection C (simple 4) * rootReflection C (simple 3) *
    rootReflection C (simple 5)) ^ 4

variable (e : X ≃ₗ[ℚ] RationalSpace) (simple : Fin 7 → I)
  (hsimple : ∀ i, e (P.root (simple i)) = coordinateVector i)
  (hpair : ∀ i x, P.coroot' (simple i) x = cartanPairing (e x) i)

include hsimple hpair in
private theorem simple_action (i : Fin 7) (x : X) :
    e ((C.rootWeyl (rootReflection C (simple i))) • x) = simpleReflection i (e x) := by
  rw [rootReflection_apply, P.reflection_apply, map_sub, map_smul,
    hpair, hsimple, simpleReflection_formula]

include hsimple hpair in
private theorem d4_action (x : X) :
    e ((C.rootWeyl (originalD4Word C simple)) • x) = d4Word (e x) := by
  simp only [originalD4Word, pow_succ, pow_zero, mul_one, map_mul, map_one,
    mul_smul, one_smul, simple_action C e simple hsimple hpair]
  trace_state
  rfl

include hsimple hpair in
private theorem d5_action (x : X) :
    e ((C.rootWeyl (originalD5Word C simple)) • x) = d5Word (e x) := by
  simp only [originalD5Word, pow_succ, pow_zero, mul_one, map_mul, map_one,
    mul_smul, one_smul, simple_action C e simple hsimple hpair]
  trace_state
  rfl

private theorem d4Word_fixed (x : RationalSpace)
    (h1 : simpleReflection 1 x = x) (h2 : simpleReflection 2 x = x)
    (h3 : simpleReflection 3 x = x) (h4 : simpleReflection 4 x = x) :
    d4Word x = x := by
  change simpleReflection 1 (simpleReflection 2 (simpleReflection 3 (simpleReflection 4 (simpleReflection 1 (simpleReflection 2 (simpleReflection 3 (simpleReflection 4 (simpleReflection 1 (simpleReflection 2 (simpleReflection 3 (simpleReflection 4 (x)))))))))))) = x
  simp only [h1, h2, h3, h4]

private theorem d4Word_theta :
    d4Word (integralEmbedding (-affineRoot)) = integralEmbedding (-affineRoot) := by
  apply d4Word_fixed
  all_goals funext k
  all_goals fin_cases k
  all_goals norm_num [simpleReflection, thetaReflection, integralEmbedding,
    rationalCoordinates, affineRoot, coordinateVector, Pi.single_apply,
    Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff]
  all_goals try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
    Fin.induction.go, Fin.ofNat]
  all_goals norm_num

private theorem d4Word_alpha7 : d4Word (coordinateVector 6) = coordinateVector 6 := by
  apply d4Word_fixed
  all_goals funext k
  all_goals fin_cases k
  all_goals norm_num [simpleReflection, thetaReflection, integralEmbedding,
    rationalCoordinates, affineRoot, coordinateVector, Pi.single_apply,
    Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff]
  all_goals try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
    Fin.induction.go, Fin.ofNat]
  all_goals norm_num

private theorem d4Word_simple_member (j : Fin 7)
    (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) :
    d4Word (coordinateVector j) = -coordinateVector j := by
  rcases hj with rfl | rfl | rfl | rfl
  · have hi : (![1, 2, 3, 4] (0 : Fin 4) : Fin 7) = 1 := rfl
    exact Eq.mp (congrArg (fun j : Fin 7 =>
      d4Word (coordinateVector j) = -coordinateVector j) hi) (d4Word_simple (0 : Fin 4))
  · have hi : (![1, 2, 3, 4] (1 : Fin 4) : Fin 7) = 2 := rfl
    exact Eq.mp (congrArg (fun j : Fin 7 =>
      d4Word (coordinateVector j) = -coordinateVector j) hi) (d4Word_simple (1 : Fin 4))
  · have hi : (![1, 2, 3, 4] (2 : Fin 4) : Fin 7) = 3 := rfl
    exact Eq.mp (congrArg (fun j : Fin 7 =>
      d4Word (coordinateVector j) = -coordinateVector j) hi) (d4Word_simple (2 : Fin 4))
  · have hi : (![1, 2, 3, 4] (3 : Fin 4) : Fin 7) = 4 := rfl
    exact Eq.mp (congrArg (fun j : Fin 7 =>
      d4Word (coordinateVector j) = -coordinateVector j) hi) (d4Word_simple (3 : Fin 4))

private theorem d5Word_simple_entry (i : Fin 5) (a c : Fin 7)
    (ha : ![1, 2, 3, 4, 5] i = a) (hc : ![2, 1, 3, 4, 5] i = c) :
    d5Word (coordinateVector a) = -coordinateVector c := by
  rw [← ha, ← hc]
  exact d5Word_simple i

private theorem threeVector_middle {A : Type*} (a c d : A) :
    ![a, c, d] (1 : Fin 3) = c := rfl

private theorem threeVector_last {A : Type*} (a c d : A) :
    ![a, c, d] (2 : Fin 3) = d := rfl

private theorem middle_wall_quotient (y : RationalSpace) :
    coordinateMap (d5Word (d4Word y)) = wallCoordinate 1 (coordinateMap y) := by
  have hi : wallWord (1 : Fin 3) = (fun z => d5Word (d4Word z)) := by
    have hdef : wallWord =
        ![thetaReflection, (fun z => d5Word (d4Word z)), simpleReflection 6] := rfl
    exact (congrFun hdef (1 : Fin 3)).trans
      (threeVector_middle thetaReflection (fun z => d5Word (d4Word z)) (simpleReflection 6))
  have happ : wallWord (1 : Fin 3) y = d5Word (d4Word y) := congrFun hi y
  calc
    coordinateMap (d5Word (d4Word y)) = coordinateMap (wallWord (1 : Fin 3) y) :=
      congrArg coordinateMap happ.symm
    _ = wallCoordinate 1 (coordinateMap y) := wallWord_quotient 1 y

include hsimple hpair in
/-- The three all-vector actions of the SAME actual longest walls. -/
theorem original_wall_coordinates
    (hsupport : ∀ i, simple i ∈ b.support)
    (theta : I) (htheta : e (P.root theta) = integralEmbedding (-affineRoot))
    (hcoroot : P.coroot theta =
      ∑ i, integralEmbedding (-affineRoot) i • P.coroot (simple i))
    (longest : SubsystemLongestChoices C)
    (base : Fin 3 → P.Base)
    (hbase : ∀ i, insert (![theta, simple 5, simple 6] i) (d4Indices.image simple) ⊆
      (base i).support) :
    ∀ (i : Fin 3) (x : X),
      coordinateMap (e ((C.rootWeyl
        (wall C longest (base i) (d4Indices.image simple) (![theta, simple 5, simple 6] i))) • x)) =
      wallCoordinate i (coordinateMap (e x)) := by
  let J := d4Indices.image simple
  let w4 := originalD4Word C simple
  let w5 := originalD5Word C simple
  let rt := rootReflection C theta
  let r7 := rootReflection C (simple 6)
  have hsmem (K : Finset I) (j : Fin 7) (hj : simple j ∈ K) :
      rootReflection C (simple j) ∈ subsystem C K := rootReflection_mem C K _ hj
  have h4mem (K : Finset I) (hJK : J ⊆ K) : w4 ∈ subsystem C K := by
    apply Subgroup.pow_mem
    apply Subgroup.mul_mem
    · apply Subgroup.mul_mem
      · apply Subgroup.mul_mem
        · exact hsmem K 1 (hJK (Finset.mem_image.mpr ⟨1, by decide, rfl⟩))
        · exact hsmem K 2 (hJK (Finset.mem_image.mpr ⟨2, by decide, rfl⟩))
      · exact hsmem K 3 (hJK (Finset.mem_image.mpr ⟨3, by decide, rfl⟩))
    · exact hsmem K 4 (hJK (Finset.mem_image.mpr ⟨4, by decide, rfl⟩))
  have h4neg (B : P.Base) (hJB : J ⊆ B.support) :
      ∀ a ∈ J, ∃ j ∈ B.support, (C.rootWeyl w4) • P.root a = -P.root j := by
    intro a ha
    refine ⟨a, hJB ha, ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    apply e.injective
    rw [map_neg, d4_action C e simple hsimple hpair, hsimple]
    have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
      simpa [d4Indices] using hj
    exact d4Word_simple_member j hj'
  have h4long (B : P.Base) (hJB : J ⊆ B.support) : w4 = longest.value B J :=
    equals_longest_of_negative_simple C longest B J hJB w4 (h4mem J (fun _ h => h))
      (h4neg B hJB)
  have hJb : J ⊆ b.support := by
    rintro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact hsupport j
  let standard : StandardLongestChoices C :=
    { value := longest.value b
      in_subgroup := longest.in_subgroup b
      reverses := longest.reverses b }
  have h4sq : w4 * w4 = 1 := by
    have h := CarterLongestUniquenessR15.longest_square C standard J hJb
    change longest.value b J ^ 2 = 1 at h
    rw [← h4long b hJb, pow_two] at h
    exact h
  have ht_action (x : X) : e ((C.rootWeyl rt) • x) = thetaReflection (e x) := by
    have hc : P.coroot' theta x = (e x) 0 := by
      change P.toLinearMap x (P.coroot theta) = (e x) 0
      rw [hcoroot, map_sum]
      simp only [map_smul, smul_eq_mul]
      change (∑ i, integralEmbedding (-affineRoot) i * P.coroot' (simple i) x) = _
      simp only [hpair]
      exact theta_pairing (e x)
    rw [rootReflection_apply, P.reflection_apply, map_sub, map_smul, htheta,
      hc, thetaReflection_formula]
  have hword_action (i : Fin 3) (x : X) :
      e ((C.rootWeyl (![rt * w4, w5, r7 * w4] i)) • x) =
        (![fun y => thetaReflection (d4Word y), d5Word,
          fun y => simpleReflection 6 (d4Word y)] i) (e x) := by
    fin_cases i
    all_goals simp only [Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ']
    · have hd4 (y : X) : e ((C.rootWeyl w4) • y) = d4Word (e y) :=
        d4_action C e simple hsimple hpair y
      rw [map_mul, mul_smul, ht_action, hd4]
    · exact d5_action C e simple hsimple hpair x
    · have hd4 (y : X) : e ((C.rootWeyl w4) • y) = d4Word (e y) :=
        d4_action C e simple hsimple hpair y
      have hr7 (y : X) : e ((C.rootWeyl r7) • y) = simpleReflection 6 (e y) :=
        simple_action C e simple hsimple hpair 6 y
      rw [map_mul, mul_smul, hr7, hd4]
  have hKlong (i : Fin 3) :
      (![rt * w4, w5, r7 * w4] i) =
        longest.value (base i) (insert (![theta, simple 5, simple 6] i) J) := by
    apply equals_longest_of_negative_simple C longest (base i) _ (hbase i)
    · fin_cases i
      · exact Subgroup.mul_mem _ (rootReflection_mem C _ theta (Finset.mem_insert_self _ _))
          (h4mem _ (Finset.subset_insert _ _))
      · apply Subgroup.pow_mem
        repeat' apply Subgroup.mul_mem
        all_goals apply rootReflection_mem C
        all_goals simp [J, d4Indices]
      · exact Subgroup.mul_mem _ (rootReflection_mem C _ (simple 6) (Finset.mem_insert_self _ _))
          (h4mem _ (Finset.subset_insert _ _))
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · refine ⟨![theta, simple 5, simple 6] i, hbase i (Finset.mem_insert_self _ _), ?_⟩
        apply e.injective
        rw [map_neg, hword_action]
        fin_cases i
        all_goals simp only [Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ']
        · rw [htheta, d4Word_theta]
          funext j
          fin_cases j
          all_goals norm_num [simpleReflection, thetaReflection, integralEmbedding,
            rationalCoordinates, affineRoot, coordinateVector, Pi.single_apply,
            Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff]
          all_goals try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
            Fin.induction.go, Fin.ofNat]
          all_goals norm_num
        · rw [hsimple]
          exact d5Word_simple_entry 4 5 5 rfl rfl
        · rw [hsimple, d4Word_alpha7]
          funext j
          fin_cases j
          all_goals norm_num [simpleReflection, thetaReflection, integralEmbedding,
            rationalCoordinates, affineRoot, coordinateVector, Pi.single_apply,
            Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff]
          all_goals try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
            Fin.induction.go, Fin.ofNat]
          all_goals norm_num
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
        have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simpa [d4Indices] using hj
        fin_cases i
        · refine ⟨simple j, hbase 0 (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, hj, rfl⟩)), ?_⟩
          apply e.injective
          rw [map_neg, hword_action, hsimple]
          simp only [Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ']
          rw [d4Word_simple_member j hj']
          rcases hj' with rfl | rfl | rfl | rfl
          all_goals funext k
          all_goals fin_cases k
          all_goals norm_num [simpleReflection, thetaReflection, integralEmbedding,
            rationalCoordinates, affineRoot, coordinateVector, Pi.single_apply,
            Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff]
          all_goals try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
            Fin.induction.go, Fin.ofNat]
          all_goals norm_num
        · let j' : Fin 7 := if j = 1 then 2 else if j = 2 then 1 else j
          have hj'J : j' ∈ d4Indices := by
            rcases hj' with rfl | rfl | rfl | rfl <;> simp [j', d4Indices]
          refine ⟨simple j', hbase 1 (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j', hj'J, rfl⟩)), ?_⟩
          apply e.injective
          rw [map_neg, hword_action, hsimple, hsimple]
          simp only [Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ']
          rcases hj' with rfl | rfl | rfl | rfl
          · have hjv : j' = (2 : Fin 7) := by norm_num [j']
            rw [hjv]
            exact d5Word_simple_entry 0 1 2 rfl rfl
          · have hjv : j' = (1 : Fin 7) := by norm_num [j']
            rw [hjv]
            exact d5Word_simple_entry 1 2 1 rfl rfl
          · have hjv : j' = (3 : Fin 7) := by
              simp only [j', if_neg (by decide : (3 : Fin 7) ≠ 1),
                if_neg (by decide : (3 : Fin 7) ≠ 2)]
            rw [hjv]
            exact d5Word_simple_entry 2 3 3 rfl rfl
          · have hjv : j' = (4 : Fin 7) := by
              simp only [j', if_neg (by decide : (4 : Fin 7) ≠ 1),
                if_neg (by decide : (4 : Fin 7) ≠ 2)]
            rw [hjv]
            exact d5Word_simple_entry 3 4 4 rfl rfl
        · refine ⟨simple j, hbase 2 (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, hj, rfl⟩)), ?_⟩
          apply e.injective
          rw [map_neg, hword_action, hsimple]
          simp only [Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ']
          rw [d4Word_simple_member j hj']
          rcases hj' with rfl | rfl | rfl | rfl
          all_goals funext k
          all_goals fin_cases k
          all_goals norm_num [simpleReflection, thetaReflection, integralEmbedding,
            rationalCoordinates, affineRoot, coordinateVector, Pi.single_apply,
            Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff]
          all_goals try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
            Fin.induction.go, Fin.ofNat]
          all_goals norm_num
  intro i x
  have hJbase : J ⊆ (base i).support :=
    (Finset.subset_insert _ _).trans (hbase i)
  have hw : wall C longest (base i) J (![theta, simple 5, simple 6] i) =
      ![rt, w5 * w4, r7] i := by
    rw [wall, ← hKlong, ← h4long (base i) hJbase]
    fin_cases i <;> simp only [Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ', mul_assoc, h4sq, mul_one]
  rw [hw]
  fin_cases i
  all_goals simp only [Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ']
  · rw [ht_action]
    have hi : wallWord (0 : Fin 3) = thetaReflection := rfl
    exact Eq.mp (congrArg (fun f : RationalSpace → RationalSpace =>
      coordinateMap (f (e x)) = wallCoordinate 0 (coordinateMap (e x))) hi)
      (wallWord_quotient 0 (e x))
  · rw [map_mul, mul_smul, d5_action C e simple hsimple hpair,
      d4_action C e simple hsimple hpair]
    exact middle_wall_quotient (e x)
  · rw [simple_action C e simple hsimple hpair]
    have hi : wallWord (2 : Fin 3) = simpleReflection 6 := by
      have hdef : wallWord =
          ![thetaReflection, (fun y => d5Word (d4Word y)), simpleReflection 6] := rfl
      exact (congrFun hdef (2 : Fin 3)).trans
        (threeVector_last thetaReflection (fun y => d5Word (d4Word y)) (simpleReflection 6))
    exact Eq.mp (congrArg (fun f : RationalSpace → RationalSpace =>
      coordinateMap (f (e x)) = wallCoordinate 2 (coordinateMap (e x))) hi)
      (wallWord_quotient 2 (e x))

end Feit.E7A1D6OriginalLongestWallsR58
