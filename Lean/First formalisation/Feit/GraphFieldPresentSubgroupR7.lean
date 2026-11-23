import Feit.LinearGraphFieldWordsR6

/-! Subgroups of the literal graph-times-cyclic-field product which contain
pure graph. Their field image determines the entire subgroup. The cardinal,
canonical field generator and graph/field generation are proved from that
membership, with no selected generator or order premise beyond the actual
ambient cyclic generator. -/

noncomputable section
open scoped Classical
namespace Feit.GraphFieldPresentSubgroupR7
open Subgroup CyclicSubgroupCanonicalGeneratorR6

variable (G : Type*) [CommGroup G] [Finite G] [IsCyclic G]
  (H : Subgroup (Multiplicative (ZMod 2) × G))
  (hgraph : (Multiplicative.ofAdd (1:ZMod 2),(1:G))∈H)

def fieldImage : Subgroup G := H.map (MonoidHom.snd (Multiplicative (ZMod 2)) G)

include hgraph in
theorem mem_iff (a : Multiplicative (ZMod 2)) (b : G) :
    (a,b)∈H ↔ b∈fieldImage G H := by
  constructor
  · intro hab
    exact ⟨(a,b),hab,rfl⟩
  · rintro ⟨x,hx,he⟩
    have hx' : (x.1,b)∈H := by
      change x.2=b at he
      rw [←he]
      exact hx
    have hfield : ((1:Multiplicative (ZMod 2)),b)∈H := by
      rcases LinearGraphFieldWordsR6.graph_coordinate_cases x.1 with ha | ha
      · simpa only [ha] using hx'
      · have hm := H.mul_mem hgraph hx'
        simpa only [Prod.mk_mul_mk,ha,one_mul,
          show Multiplicative.ofAdd (1:ZMod 2)*Multiplicative.ofAdd (1:ZMod 2)=1 by decide] using hm
    rcases LinearGraphFieldWordsR6.graph_coordinate_cases a with rfl | rfl
    · exact hfield
    · simpa only [Prod.mk_mul_mk,mul_one,one_mul] using H.mul_mem hgraph hfield

def productEquiv : H ≃ Multiplicative (ZMod 2) × fieldImage G H where
  toFun x := (x.val.1,⟨x.val.2,(mem_iff G H hgraph _ _).mp x.property⟩)
  invFun x := ⟨(x.1,x.2.val),(mem_iff G H hgraph _ _).mpr x.2.property⟩
  left_inv x := by apply Subtype.ext; exact Prod.eta _
  right_inv x := by cases x; rfl

include hgraph in
theorem card_eq : Nat.card H=2*Nat.card (fieldImage G H) := by
  rw [Nat.card_congr (productEquiv G H hgraph),Nat.card_prod]
  change Nat.card (ZMod 2)*_=2*_
  rw [Nat.card_zmod]

include hgraph in
theorem generators (phi : G) (hphi : orderOf phi=Nat.card G) :
    H=Subgroup.zpowers (Multiplicative.ofAdd (1:ZMod 2),(1:G)) ⊔
      Subgroup.zpowers ((1:Multiplicative (ZMod 2)),phi^(Nat.card G/Nat.card (fieldImage G H))) := by
  let t := phi^(Nat.card G/Nat.card (fieldImage G H))
  let J := Subgroup.zpowers (Multiplicative.ofAdd (1:ZMod 2),(1:G)) ⊔
    Subgroup.zpowers ((1:Multiplicative (ZMod 2)),t)
  have ht : t∈fieldImage G H := canonical_generator_mem G phi hphi _
  have hfield : ((1:Multiplicative (ZMod 2)),t)∈H := (mem_iff G H hgraph _ _).mpr ht
  have hge : fieldImage G H=Subgroup.zpowers t := subgroup_eq_canonical_zpowers G phi hphi _
  apply le_antisymm
  · rintro ⟨a,b⟩ hx
    have hb : b∈Subgroup.zpowers t := hge ▸ (mem_iff G H hgraph a b).mp hx
    obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    have hz : ((1:Multiplicative (ZMod 2)),t^z)∈J := by
      have hmem : ((1:Multiplicative (ZMod 2)),t)∈J := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      have hp := J.zpow_mem hmem z
      change ((1:Multiplicative (ZMod 2))^z,t^z)∈J at hp
      simpa only [one_zpow] using hp
    rcases LinearGraphFieldWordsR6.graph_coordinate_cases a with rfl | rfl
    · exact hz
    · have hg : (Multiplicative.ofAdd (1:ZMod 2),(1:G))∈J := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
      simpa only [Prod.mk_mul_mk,mul_one,one_mul] using J.mul_mem hg hz
  · exact sup_le (Subgroup.zpowers_le.mpr hgraph) (Subgroup.zpowers_le.mpr hfield)

include hgraph in
theorem step_relations :
    Nat.card (fieldImage G H)∣Nat.card G ∧
    0<Nat.card G/Nat.card (fieldImage G H) ∧
    (Nat.card G/Nat.card (fieldImage G H))*Nat.card (fieldImage G H)=Nat.card G := by
  have hd := Subgroup.card_subgroup_dvd_card (fieldImage G H)
  exact ⟨hd,canonical_step_pos G _,Nat.div_mul_cancel hd⟩

end Feit.GraphFieldPresentSubgroupR7
