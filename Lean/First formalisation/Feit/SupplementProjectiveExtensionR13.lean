import Feit.CommonLift
import Feit.OuterActions

/-! Glue the original normal representation and supplement operators using the
actual normalized transversal in H. Agreement on the intersection proves
decomposition independence; covariance and the supplement factor law prove
the same quotient factor on the whole original ambient group. -/
noncomputable section
namespace Feit.SupplementProjectiveExtensionR13

variable {A B : Type*} [Group A] [Group B]
  (N H : Subgroup A) [N.Normal]
  (cover : ∀ a : A, ∃ n : N, ∃ h : H, a = (n : A) * (h : A))
  (ρ : N →* B) (u : H → B)

/-- The operator defined from the actual CommonLift transversal in H. -/
def extend (a : A) : B :=
  ρ (CommonLift.normalPart N H cover a) *
    u (CommonLift.representative N H cover (QuotientGroup.mk' N a))

theorem extend_normal_mul (n : N) (a : A) :
    extend N H cover ρ u ((n : A) * a) = ρ n * extend N H cover ρ u a := by
  have hn : QuotientGroup.mk' N (n : A) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr n.property
  simp only [extend, CommonLift.normalPart_mul_left, map_mul, hn, one_mul, mul_assoc]

theorem extend_one (hu : u 1 = 1) : extend N H cover ρ u 1 = 1 := by
  simp only [extend, CommonLift.normalPart_one, map_one,
    CommonLift.representative_one, hu, one_mul]

theorem extend_normal (hu : u 1 = 1) (n : N) :
    extend N H cover ρ u (n : A) = ρ n := by
  have ht := extend_normal_mul N H cover ρ u n 1
  simpa only [mul_one, extend_one N H cover ρ u hu] using ht

theorem extend_supplement
    (hleft : ∀ (n : N) (hn : (n : A) ∈ H) (h : H),
      u (⟨(n : A), hn⟩ * h) = ρ n * u h) (h : H) :
    extend N H cover ρ u (h : A) = u h := by
  let n := CommonLift.normalPart N H cover (h : A)
  let s := CommonLift.representative N H cover (QuotientGroup.mk' N (h : A))
  have hn : (n : A) ∈ H :=
    H.mul_mem h.property (H.inv_mem s.property)
  have hns : (⟨(n : A), hn⟩ : H) * s = h := by
    apply Subtype.ext
    exact CommonLift.normalPart_factor N H cover (h : A)
  change ρ n * u s = u h
  exact (hleft n hn s).symm.trans (congrArg u hns)

/-- Every original factorization gives the same constructed operator. -/
theorem extend_normal_supplement
    (hleft : ∀ (n : N) (hn : (n : A) ∈ H) (h : H),
      u (⟨(n : A), hn⟩ * h) = ρ n * u h) (n : N) (h : H) :
    extend N H cover ρ u ((n : A) * (h : A)) = ρ n * u h := by
  rw [extend_normal_mul, extend_supplement N H cover ρ u hleft]

include cover in
theorem decomposition_independent
    (hleft : ∀ (n : N) (hn : (n : A) ∈ H) (h : H),
      u (⟨(n : A), hn⟩ * h) = ρ n * u h)
    (n m : N) (h k : H) (he : (n : A) * (h : A) = (m : A) * (k : A)) :
    ρ n * u h = ρ m * u k := by
  rw [← extend_normal_supplement N H cover ρ u hleft,
    ← extend_normal_supplement N H cover ρ u hleft, he]

theorem extend_mul_normal
    (hleft : ∀ (n : N) (hn : (n : A) ∈ H) (h : H),
      u (⟨(n : A), hn⟩ * h) = ρ n * u h)
    (hcov : ∀ (h : H) (n : N),
      u h * ρ n = ρ (conjugationAction N (h : A) n) * u h)
    (a : A) (n : N) :
    extend N H cover ρ u (a * (n : A)) = extend N H cover ρ u a * ρ n := by
  obtain ⟨m, h, rfl⟩ := cover a
  have he : ((m : A) * (h : A)) * (n : A) =
      ((m * conjugationAction N (h : A) n : N) : A) * (h : A) := by
    simp [conjugationAction_apply_coe, mul_assoc]
  rw [he, extend_normal_supplement N H cover ρ u hleft,
    extend_normal_supplement N H cover ρ u hleft, map_mul]
  calc
    (ρ m * ρ (conjugationAction N (h : A) n)) * u h =
        ρ m * (u h * ρ n) := by rw [hcov, mul_assoc]
    _ = (ρ m * u h) * ρ n := (mul_assoc _ _ _).symm

theorem extend_intertwines
    (hleft : ∀ (n : N) (hn : (n : A) ∈ H) (h : H),
      u (⟨(n : A), hn⟩ * h) = ρ n * u h)
    (hcov : ∀ (h : H) (n : N),
      u h * ρ n = ρ (conjugationAction N (h : A) n) * u h)
    (a : A) (n : N) :
    extend N H cover ρ u a * ρ n =
      ρ (conjugationAction N a n) * extend N H cover ρ u a := by
  have he : a * (n : A) = (conjugationAction N a n : A) * a := by
    simp [conjugationAction_apply_coe, mul_assoc]
  rw [← extend_mul_normal N H cover ρ u hleft hcov, he, extend_normal_mul]

variable {Z : Type*} [CommGroup Z]
  (c : (A ⧸ N) → (A ⧸ N) → Z) (ι : Z →* B)

/-- The required intersection multiplication is derived from the original
normalized supplement factor and its actual normal restriction. -/
theorem supplement_normal_mul
    (hc : ∀ x, c 1 x = 1)
    (hnormal : ∀ (n : N) (hn : (n : A) ∈ H), u ⟨(n : A), hn⟩ = ρ n)
    (hmul : ∀ h k : H, u h * u k =
      ι (c (QuotientGroup.mk' N (h : A)) (QuotientGroup.mk' N (k : A))) * u (h * k))
    (n : N) (hn : (n : A) ∈ H) (h : H) :
    u (⟨(n : A), hn⟩ * h) = ρ n * u h := by
  have hnq : QuotientGroup.mk' N (n : A) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr n.property
  have ht := hmul ⟨(n : A), hn⟩ h
  rw [hnormal n hn, hnq, hc, map_one, one_mul] at ht
  exact ht.symm

/-- The whole ambient system has exactly the supplied supplement factor on
the genuine quotient A/N; the upper factor is a conclusion. -/
theorem extend_mul
    (hc : ∀ x, c 1 x = 1)
    (hcentral : ∀ (z : Z) (n : N), Commute (ι z) (ρ n))
    (hnormal : ∀ (n : N) (hn : (n : A) ∈ H), u ⟨(n : A), hn⟩ = ρ n)
    (hmul : ∀ h k : H, u h * u k =
      ι (c (QuotientGroup.mk' N (h : A)) (QuotientGroup.mk' N (k : A))) * u (h * k))
    (hcov : ∀ (h : H) (n : N),
      u h * ρ n = ρ (conjugationAction N (h : A) n) * u h)
    (a b : A) :
    extend N H cover ρ u a * extend N H cover ρ u b =
      ι (c (QuotientGroup.mk' N a) (QuotientGroup.mk' N b)) *
        extend N H cover ρ u (a * b) := by
  have hleft := supplement_normal_mul N H ρ u c ι hc hnormal hmul
  obtain ⟨n, h, rfl⟩ := cover a
  obtain ⟨m, k, rfl⟩ := cover b
  have hnq : QuotientGroup.mk' N (n : A) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr n.property
  have hmq : QuotientGroup.mk' N (m : A) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr m.property
  have hnh : QuotientGroup.mk' N ((n : A) * (h : A)) =
      QuotientGroup.mk' N (h : A) := by rw [map_mul, hnq, one_mul]
  have hmk : QuotientGroup.mk' N ((m : A) * (k : A)) =
      QuotientGroup.mk' N (k : A) := by rw [map_mul, hmq, one_mul]
  have hab : ((n : A) * (h : A)) * ((m : A) * (k : A)) =
      ((n * conjugationAction N (h : A) m : N) : A) * ((h * k : H) : A) := by
    simp [conjugationAction_apply_coe, mul_assoc]
  rw [extend_normal_supplement N H cover ρ u hleft n h,
    extend_normal_supplement N H cover ρ u hleft m k, hab,
    extend_normal_supplement N H cover ρ u hleft, hnh, hmk]
  calc
    (ρ n * u h) * (ρ m * u k) =
        ρ (n * conjugationAction N (h : A) m) * (u h * u k) := by
      rw [map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (u h), hcov]
      simp only [mul_assoc]
    _ = ρ (n * conjugationAction N (h : A) m) *
        (ι (c (QuotientGroup.mk' N (h : A)) (QuotientGroup.mk' N (k : A))) * u (h * k)) := by
      rw [hmul]
    _ = ι (c (QuotientGroup.mk' N (h : A)) (QuotientGroup.mk' N (k : A))) *
        (ρ (n * conjugationAction N (h : A) m) * u (h * k)) := by
      rw [← mul_assoc, ← (hcentral _ _).eq, mul_assoc]

end Feit.SupplementProjectiveExtensionR13
