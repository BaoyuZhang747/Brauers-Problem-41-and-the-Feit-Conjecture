import Feit.MarkedUnitaryRetainedPacketR6
import Feit.OrdinaryIntersectionPacketCovarianceR6

/-! The actual standard SU parabolic is equivalent to its original image
inside the standard GU parabolic. Literal values intertwine the selected
factor action and preserve the same inflated Levi constituent. -/

noncomputable section
namespace Feit.MarkedUnitaryOriginalPacketR6
open MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryDeterminantR6
open MarkedUnitaryStandardInflationPacketsR6 MarkedUnitaryRetainedPacketR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open OrdinaryCyclicPacketSumR6 OrdinarySurjectiveInflationR6
open OrdinaryIntersectionPacketCovarianceR6 SelectorStabilizerGeometryR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

local instance : Finite (unitaryLevi F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardParabolic F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def originalToLower : standardSpecialParabolic F K hquad l v →* standardLower F K hquad l v where
  toFun u := ⟨⟨toGU F K hquad (2*l+v) u.val,
    (special_mem_iff F K hquad l v u.val).mp u.property⟩,⟨u.val,rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem originalToLower_bijective : Function.Bijective (originalToLower F K hquad l v) := by
  constructor
  · intro x y he
    apply Subtype.ext
    apply inclusion_injective F K hquad l v
    exact congrArg (fun z : standardLower F K hquad l v => z.val.val) he
  · intro g
    obtain ⟨u,hu⟩ := g.property
    have hp : u∈standardSpecialParabolic F K hquad l v := by
      apply (special_mem_iff F K hquad l v u).mpr
      rw [hu]
      exact g.val.property
    refine ⟨⟨u,hp⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hu

def originalEquiv : standardSpecialParabolic F K hquad l v ≃* standardLower F K hquad l v :=
  MulEquiv.ofBijective (originalToLower F K hquad l v) (originalToLower_bijective F K hquad l v)

theorem originalEquiv_val (u : standardSpecialParabolic F K hquad l v) :
    (originalEquiv F K hquad l v u).val.val=toGU F K hquad (2*l+v) u.val := rfl

def originalInflated (beta : Irr (leviSpecial F K hquad l v)) :
    Irr (standardSpecialParabolic F K hquad l v) :=
  VirtualFiberProduct.pullbackIrr (originalEquiv F K hquad l v)
    (inflate (lowerProjection F K hquad l v) (lowerProjection_surjective F K hquad l v) beta)

theorem originalInflated_apply (beta : Irr (leviSpecial F K hquad l v))
    (u : standardSpecialParabolic F K hquad l v) :
    originalInflated F K hquad l v beta u=
      beta (lowerProjection F K hquad l v (originalEquiv F K hquad l v u)) := by
  rw [originalInflated,VirtualFiberProduct.pullbackIrr_apply,inflate_apply]

variable (b : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v))
  (E : MulAut (standardGU F K hquad (2*l+v)))
  (hE : ∀ x, E (toGU F K hquad (2*l+v) x)=toGU F K hquad (2*l+v) (b.val x))
  (EP : MulAut (standardParabolic F K hquad l v)) (hEP : ∀ t, (EP t).val=E t.val)

theorem action_square (u : standardSpecialParabolic F K hquad l v) :
    originalEquiv F K hquad l v (restrictionHom (standardSpecialParabolic F K hquad l v) b u)=
      lowerAction F K hquad l v b E hE EP hEP (originalEquiv F K hquad l v u) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [lowerAction_toGU F K hquad l v b E hE EP hEP _ u.val (originalEquiv_val F K hquad l v u)]
  rfl

theorem original_same_packet (psi : Irr (unitaryLevi F K hquad l v))
    (theta beta : Packet (leviSpecial F K hquad l v) psi)
    (hpacket : Irr.automorphism (lowerAction F K hquad l v b E hE EP hEP)
      (packetEquiv F K hquad l v psi theta).val=(packetEquiv F K hquad l v psi beta).val) :
    Irr.automorphism (restrictionHom (standardSpecialParabolic F K hquad l v) b)
      (originalInflated F K hquad l v theta.val)=originalInflated F K hquad l v beta.val := by
  unfold originalInflated
  rw [pullback_automorphism (originalEquiv F K hquad l v)
    (restrictionHom (standardSpecialParabolic F K hquad l v) b)
    (lowerAction F K hquad l v b E hE EP hEP) (action_square F K hquad l v b E hE EP hEP)]
  exact congrArg (VirtualFiberProduct.pullbackIrr (originalEquiv F K hquad l v)) hpacket

end Feit.MarkedUnitaryOriginalPacketR6
