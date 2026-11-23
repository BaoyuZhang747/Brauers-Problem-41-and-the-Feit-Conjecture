import Feit.EmbeddedPairAutomorphismsR3
import Feit.VirtualFiberProductTransport

/-! The original EFR12/QOF actor argument on the SAME geometric pair.
Literal equivariance of U and theta transports their restriction pairing.
The proved unique inner orbit of contributing pairs then corrects every
member of the full character stabilizer. Geometry and orbit uniqueness are
INTERNAL original application obligations, not published outcome inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalPairActorR54
open SelectorStabilizerGeometryR2 EmbeddedPairAutomorphismsR3

variable {N X : Type} [Group N] [Finite N] [MulAction (MulAut N) X]
  (U : X → Subgroup N)
  (hmap : ∀ (a : MulAut N) (x : X) (n : N), a n ∈ U (a • x) ↔ n ∈ U x)

/-- The literal restriction of the original ambient automorphism. -/
def pairEquiv (a : MulAut N) (x : X) : U x ≃* U (a • x) where
  toFun u := ⟨a u.val, (hmap a x u.val).mpr u.property⟩
  invFun v := ⟨a.symm v.val, (hmap a x (a.symm v.val)).mp (by
    simpa only [MulEquiv.apply_symm_apply] using v.property)⟩
  left_inv u := Subtype.ext (a.symm_apply_apply u.val)
  right_inv v := Subtype.ext (a.apply_symm_apply v.val)
  map_mul' u v := Subtype.ext (a.map_mul u.val v.val)

@[simp] theorem pairEquiv_apply_val (a : MulAut N) (x : X) (u : U x) :
    (pairEquiv U hmap a x u : N) = a u.val := rfl

variable (theta : ∀ x, Irr (U x))
  (htheta : ∀ (a : MulAut N) (x : X) (u : U x),
    theta (a • x) (pairEquiv U hmap a x u) = theta x u)

include hmap htheta in
/-- Fixing the original geometric pair preserves its actual subgroup and
character, with the same restricted automorphism used by the selector. -/
theorem pair_stabilizer_of_fixed (a : MulAut N) (x : X) (hfix : a • x = x) :
    a ∈ pairStabilizer (U x) (theta x) := by
  have hpres : ∀ n : N, a n ∈ U x ↔ n ∈ U x := by
    intro n
    simpa only [hfix] using hmap a x n
  apply (mem_pairStabilizer_iff (U x) (theta x) a).mpr
  refine ⟨hpres, ?_⟩
  intro u
  have htransport (y : X) (hy : a • x = y) :
      ∀ v : U x,
        theta y ⟨a v.val, by
          rw [← hy]
          exact (hmap a x v.val).mpr v.property⟩ = theta x v := by
    subst y
    intro v
    exact htheta a x v
  exact htransport x hfix u

include hmap htheta in
/-- The support invariance needed below follows from the SAME actual
restriction pairing; no support-stability conclusion is assumed. -/
theorem pairing_transport (chi : Irr N) (a : automorphisms chi) (x : X) :
    characterInnerProduct (theta (a.val • x) : U (a.val • x) → ℂ)
        (fun u => chi u.val) =
      characterInnerProduct (theta x : U x → ℂ) (fun u => chi u.val) := by
  have hp := VirtualFiberProduct.pairing_comp_equiv (pairEquiv U hmap a.val x)
    (theta (a.val • x) : U (a.val • x) → ℂ) (fun u => chi u.val)
  have ht : (fun u : U x => theta (a.val • x) (pairEquiv U hmap a.val x u)) =
      (theta x : U x → ℂ) := funext (htheta a.val x)
  have hc : (fun u : U x => chi (pairEquiv U hmap a.val x u).val) =
      (fun u : U x => chi u.val) := by
    funext u
    exact automorphisms_fixed chi a u.val
  rw [ht, hc] at hp
  exact hp.symm

include hmap htheta in
/-- Unique N-orbit of contributing geometric pairs gives the full prescribed
actor product. The lower stabilizer is the literal original U/theta one. -/
theorem full_innerProduct (chi : Irr N) (x : X)
    (hbase : characterInnerProduct (theta x : U x → ℂ) (fun u => chi u.val) ≠ 0)
    (hunique : ∀ y : X,
      characterInnerProduct (theta y : U y → ℂ) (fun u => chi u.val) ≠ 0 →
        ∃ n : N, (MulAut.conj n) • x = y) :
    SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms chi) (lowerAutomorphisms chi (U x) (theta x)) := by
  intro a
  have ha : characterInnerProduct (theta (a.val • x) : U (a.val • x) → ℂ)
      (fun u => chi u.val) ≠ 0 := by
    rw [pairing_transport U hmap theta htheta chi a x]
    exact hbase
  obtain ⟨n, hn⟩ := hunique (a.val • x) ha
  let b : MulAut N := (MulAut.conj n)⁻¹ * a.val
  have hbfix : b • x = x := by
    dsimp only [b]
    rw [mul_smul, ← hn, inv_smul_smul]
  have hbpair : b ∈ pairStabilizer (U x) (theta x) :=
    pair_stabilizer_of_fixed U hmap theta htheta b x hbfix
  have hnchi : MulAut.conj n ∈ automorphisms chi :=
    inner_le_automorphisms chi ⟨n, rfl⟩
  have hbchi : b ∈ automorphisms chi :=
    (automorphisms chi).mul_mem ((automorphisms chi).inv_mem hnchi) a.property
  refine ⟨n, ⟨b, ⟨hbpair, hbchi⟩⟩, ?_⟩
  change a.val = MulAut.conj n * ((MulAut.conj n)⁻¹ * a.val)
  rw [mul_inv_cancel_left]

end Feit.OddDOriginalPairActorR54
