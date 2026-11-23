import Feit.E7MixedLowerCoverCyclicR49

/-! Read the constructed genuine lower cover line back on the original
group.  Its projective factor law is a theorem, not an input. -/
noncomputable section
namespace Feit.E7MixedLowerProjectiveLineR49
open CentralCocycleExtension E7MixedLowerCoverBaseR49 E7MixedLowerCoverCyclicR49

variable {A Z K : Type*} [Group A] [CommGroup Z] [CommGroup K]
  (N : Subgroup A) [N.Normal] (alpha : NormalizedCentralCocycle (A ⧸ N) Z)
  (B : Subgroup A) [B.Normal] (h : A) (iota : Z →* K) (beta : B →* K)
  (hzero : ∀ b : B, ∀ a : A,
    alpha (QuotientGroup.mk' N b.val) (QuotientGroup.mk' N a) = 1)
  (lambda : A →* Z)
  (hleft : ∀ b : B, alpha (QuotientGroup.mk' N h) (QuotientGroup.mk' N b.val) = lambda b.val)
  (hright : ∀ a : A, alpha (QuotientGroup.mk' N a) (QuotientGroup.mk' N h) = 1)

theorem lift_mul (x y : A) :
    lift N alpha x * lift N alpha y =
      centralInclusion N alpha (alpha (QuotientGroup.mk' N x) (QuotientGroup.mk' N y)) *
        lift N alpha (x*y) := by
  apply Extension.ext
  · change 1*1*alpha (QuotientGroup.mk' N x) (QuotientGroup.mk' N y) =
      alpha (QuotientGroup.mk' N x) (QuotientGroup.mk' N y) * 1 *
        alpha (QuotientGroup.mk' N 1) (QuotientGroup.mk' N (x*y))
    rw [map_one,alpha.one_left]
    simp only [one_mul,mul_one]
  · change x*y=1*(x*y)
    exact (one_mul (x*y)).symm

include hzero hleft hright in
theorem exists_original_projective_line
    (htwist : ∀ b : B,
      beta (conjugationAction B h b) = (iota (lambda b.val))⁻¹ * beta b)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' B h) = ⊤)
    (omega : K)
    (hpower : omega ^ orderOf (QuotientGroup.mk' B h) =
      beta (CyclicQuotientActionExtension.powerElement B h)) :
    ∃ (Q : A → K) (Y : Extension N alpha →* K),
      Q 1 = 1 ∧
      (∀ x y, Q x * Q y =
        iota (alpha (QuotientGroup.mk' N x) (QuotientGroup.mk' N y)) * Q (x*y)) ∧
      (∀ b : B, Q b.val = beta b) ∧
      Q h = omega ∧
      (∀ x, Y x = iota x.scalar * Q x.base) := by
  obtain ⟨Y,hB,hh⟩ := exists_cover_line N alpha B h iota beta hzero lambda
    hleft hright htwist hgen omega hpower
  let Q : A → K := fun x => Y (lift N alpha x)
  have hcenter (z : Z) : Y (centralInclusion N alpha z) = iota z := by
    have hz := hB ⟨centralInclusion N alpha z,by change (1:A)∈B;exact B.one_mem⟩
    change Y (centralInclusion N alpha z) = iota z * beta 1 at hz
    simpa only [map_one,mul_one] using hz
  refine ⟨Q,Y,?_,?_,?_,hh,?_⟩
  · change Y 1 = 1
    exact map_one Y
  · intro x y
    change Y (lift N alpha x) * Y (lift N alpha y) = _
    rw [← map_mul,lift_mul,map_mul,hcenter]
  · intro b
    have hb := hB ⟨lift N alpha b.val,b.property⟩
    change Y (lift N alpha b.val) = iota 1 * beta b at hb
    simpa only [map_one,one_mul] using hb
  · intro x
    have he : x = centralInclusion N alpha x.scalar * lift N alpha x.base := by
      apply Extension.ext
      · change x.scalar = x.scalar * 1 * alpha (QuotientGroup.mk' N 1) (QuotientGroup.mk' N x.base)
        rw [map_one,alpha.one_left,mul_one,mul_one]
      · change x.base=1*x.base
        exact (one_mul x.base).symm
    calc
      Y x = Y (centralInclusion N alpha x.scalar * lift N alpha x.base) := congrArg Y he
      _ = iota x.scalar * Q x.base := by rw [map_mul,hcenter]

#check lift_mul
#check exists_original_projective_line
end Feit.E7MixedLowerProjectiveLineR49
