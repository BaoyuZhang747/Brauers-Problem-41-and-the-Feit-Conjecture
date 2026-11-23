import Feit.EmbeddedAutomorphismPairsR7
import Feit.SemidirectSourceExtensionR7

/-! The actual preferred finite action accompanies each algebraic word. The
paired B00/B0 maps injectively to the full matrix carriers; a genuine finite
field projection gives the quotient order. It does not turn algebraic matrix
corrections into finite matrices. -/
noncomputable section
set_option quotPrecheck false
namespace Feit.PairedSourceExtensionR7
open EmbeddedAutomorphismPairsR7 SemidirectFrobeniusRootR7
variable {G H : Type*} [Group G] [Group H] (j : H→*G)

def embedded (M : Subgroup G) : Subgroup (Extension j) := M.map SemidirectProduct.inl

def B00 (M : Subgroup G) (t r : pairs j) (z : G) : Subgroup (Extension j) :=
  TwoStepWordExtensionR7.middle (embedded j M) (⟨z,t⟩ : Extension j) (⟨1,r⟩ : Extension j)

def B0 (M : Subgroup G) (a t r : pairs j) (y z : G) : Subgroup (Extension j) :=
  TwoStepWordExtensionR7.upper (embedded j M) (⟨z,t⟩ : Extension j) (⟨1,r⟩ : Extension j) (⟨y,a⟩ : Extension j)

theorem forget_embedded (M : Subgroup G) :
    (embedded j M).map (forget j)=SemidirectSourceExtensionR7.embedded M := by
  rw [embedded,SemidirectSourceExtensionR7.embedded,Subgroup.map_map]
  congr 1

theorem forget_B00 (M : Subgroup G) (t r : pairs j) (z : G) :
    (B00 j M t r z).map (forget j)=SemidirectSourceExtensionR7.B00 M (algebraic j t) (algebraic j r) z := by
  simp only [B00,TwoStepWordExtensionR7.middle,Subgroup.map_sup,MonoidHom.map_closure,
    Set.image_insert_eq,Set.image_singleton,forget_embedded,forget_element,SemidirectSourceExtensionR7.B00]

theorem forget_B0 (M : Subgroup G) (a t r : pairs j) (y z : G) :
    (B0 j M a t r y z).map (forget j)=SemidirectSourceExtensionR7.B0 M (algebraic j a) (algebraic j t) (algebraic j r) y z := by
  change ((B00 j M t r z)⊔Subgroup.zpowers (⟨y,a⟩ : Extension j)).map (forget j)=_
  rw [Subgroup.map_sup,forget_B00,MonoidHom.map_zpowers,forget_element]
  rfl

private theorem mem_map_iff {X Y : Type*} [Group X] [Group Y]
    (f : X→*Y) (hf : Function.Injective f) (K : Subgroup X) (x : X) :
    f x∈K.map f ↔ x∈K := by
  constructor
  · rintro ⟨z,hz,he⟩
    exact hf he ▸ hz
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem field_normalizes (hj : Function.Injective j) (M : Subgroup G)
    (a t r : pairs j) (y z : G)
    (hA : element G y (algebraic j a)∈Subgroup.normalizer
      ((SemidirectSourceExtensionR7.B00 M (algebraic j t) (algebraic j r) z) : Set (Envelope G))) :
    (⟨y,a⟩ : Extension j)∈Subgroup.normalizer ((B00 j M t r z) : Set (Extension j)) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  have he := Subgroup.mem_normalizer_iff.mp hA (forget j x)
  rw [←forget_B00 j M t r z] at he
  have hm := mem_map_iff (forget j) (forget_injective j hj) (B00 j M t r z)
  rw [hm] at he
  have hs : element G y (algebraic j a)*forget j x*(element G y (algebraic j a))⁻¹=
      forget j ((⟨y,a⟩ : Extension j)*x*(⟨y,a⟩ : Extension j)⁻¹) := by
    rw [map_mul,map_mul,map_inv]
    rfl
  rw [hs,hm] at he
  exact he

theorem power_mem (hj : Function.Injective j) (M : Subgroup G)
    (a t r : pairs j) (y z : G) (k : ℕ)
    (hp : (element G y (algebraic j a))^k∈SemidirectSourceExtensionR7.B00 M (algebraic j t) (algebraic j r) z) :
    (⟨y,a⟩ : Extension j)^k∈B00 j M t r z := by
  apply (mem_map_iff (forget j) (forget_injective j hj) (B00 j M t r z) _).mp
  rw [map_pow,forget_element,forget_B00]
  exact hp

variable {Q : Type*} [Group Q]
def fieldProjection (pi : MulAut H→*Q) : Extension j→*Q := pi.comp (finiteProjection j)

theorem middle_le_kernel (pi : MulAut H→*Q) (M : Subgroup G) (t r : pairs j) (z : G)
    (ht : pi (finiteAction j t)=1) (hr : pi (finiteAction j r)=1) :
    B00 j M t r z≤(fieldProjection j pi).ker := by
  refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro x ⟨m,hm,rfl⟩
    change pi 1=1
    exact map_one pi
  · intro x hx
    rcases (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hx :
      x=(⟨z,t⟩ : Extension j) ∨ x=(⟨1,r⟩ : Extension j)) with rfl|rfl
    · exact ht
    · exact hr

theorem quotient_card (hj : Function.Injective j) (M : Subgroup G)
    (a t r : pairs j) (y z : G)
    (hA : (⟨y,a⟩ : Extension j)∈Subgroup.normalizer ((B00 j M t r z) : Set (Extension j)))
    [hN : ((B00 j M t r z).subgroupOf (B0 j M a t r y z)).Normal]
    (pi : MulAut H→*Q) (ht : pi (finiteAction j t)=1) (hr : pi (finiteAction j r)=1)
    (k : ℕ) (horder : orderOf (pi (finiteAction j a))=k)
    (hp : (⟨y,a⟩ : Extension j)^k∈B00 j M t r z) :
    Nat.card (B0 j M a t r y z ⧸ (B00 j M t r z).subgroupOf (B0 j M a t r y z))=k := by
  letI : ((TwoStepWordExtensionR7.middle (embedded j M) (⟨z,t⟩ : Extension j) (⟨1,r⟩ : Extension j)).subgroupOf
    (TwoStepWordExtensionR7.upper (embedded j M) (⟨z,t⟩ : Extension j) (⟨1,r⟩ : Extension j) (⟨y,a⟩ : Extension j))).Normal := hN
  exact TwoStepWordExtensionR7.quotient_card _ _ _ _ hA (fieldProjection j pi)
    (middle_le_kernel j pi M t r z ht hr) k horder hp
end Feit.PairedSourceExtensionR7
