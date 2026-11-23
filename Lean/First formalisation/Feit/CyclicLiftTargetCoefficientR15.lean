import Feit.CyclicLiftCoefficientComparisonR15
import Feit.CyclicLiftCoefficientCarrierR15

/-! The original two decompositions identify the moved radical with the
original target radical. The SAME Xi-conjugated Carter operator is then a
derived nonzero scalar multiple of an actual normalized target coefficient
operator. Nonvanishing of that averaged operator is a separate obligation. -/
noncomputable section
namespace Feit.CyclicLiftTargetCoefficientR15
open CyclicLiftGeometryR14 (lift)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (action lowerHom sourceUnit)
open CyclicLiftInflatedSourceR14 (action_lower lowerAction)
open CyclicLiftCoefficientComparisonR15
open CarterCoefficientIntertwinerR15

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]
  (phi : MulAut G) (L : Subgroup G) (n : G)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set G))
  (Ξ : Representation ℂ (carrier phi L n) V) (ρ : Representation ℂ L V)
  (hext : ∀ l : L, Ξ (lowerHom phi L n l) = ρ l)
  (P U Q W : Subgroup G)
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal]
  (hLQ : L ≤ Q) (hWQ : W ≤ Q) (hdis' : L ⊓ W = ⊥)
  (hfactor' : ∀ q : Q, ∃ l : L, ∃ w : W, (q : G) = l * w)
  [(W.subgroupOf Q).Normal]
  (hPQ : P.map (action phi (lift phi n)).toMonoidHom = Q)
  (hUW : ∀ x ∈ U, action phi (lift phi n) x ∈ W)

local notation "act" => action phi (lift phi n)
local notation "A" => sourceUnit phi L n Ξ

include hL hn hfactor hWQ hdis' hPQ hUW in
theorem mapped_radical : U.map (act).toMonoidHom = W := by
  apply le_antisymm
  · rintro x ⟨u, hu, rfl⟩
    exact hUW u hu
  · intro w hw
    have hwQ : w ∈ P.map (act).toMonoidHom := by rw [hPQ]; exact hWQ hw
    obtain ⟨p, hp, hpw⟩ := hwQ
    obtain ⟨l, u, he⟩ := hfactor ⟨p, hp⟩
    have hwprod : w = (act) (l : G) * (act) (u : G) := by
      rw [← hpw]
      change (act) p = _
      change p = (l : G) * (u : G) at he
      rw [he, map_mul]
    have hlu : (act) (l : G) = w * ((act) (u : G))⁻¹ := by rw [hwprod]; group
    have hlW : (act) (l : G) ∈ W := by
      rw [hlu]
      exact W.mul_mem hw (W.inv_mem (hUW u.val u.property))
    have hlL : (act) (l : G) ∈ L := (lowerAction phi L n hL hn l).property
    have hl1 : (act) (l : G) = 1 := by
      have hb : (act) (l : G) ∈ L ⊓ W := ⟨hlL, hlW⟩
      rw [hdis'] at hb
      exact hb
    refine ⟨u.val, u.property, ?_⟩
    change (act) (u : G) = w
    simpa only [hl1, one_mul] using hwprod.symm

variable [Representation.IsIrreducible ρ]
  (t : G) (ht : t ∈ Subgroup.normalizer (L : Set G))
  (T : (Module.End ℂ V)ˣ)
  (hT : ∀ (l : L) (v : V), T.val (ρ (inverseLeviAction L t ht l) v) = ρ l (T.val v))

theorem exists_normalized_target_operator (m : ℕ) (hm : t ^ m ∈ L) :
    ∃ S : (Module.End ℂ V)ˣ, ∃ c : ℂˣ,
      ∃ hS : ∀ (l : L) (v : V),
        S.val (ρ (inverseLeviAction L ((act) t) (moved_normalizer phi L n hL hn t ht) l) v) =
          ρ l (S.val v),
      S ^ m = ρ.asGroupHom (lowerAction phi L n hL hn ⟨t ^ m, hm⟩) ∧
      movedUnit phi L n Ξ T = CyclicIrreducibleExtension.scalarUnit c * S ∧
      CyclicLiftCoefficientCarrierR15.movedMap phi L n hL hn Ξ ρ hext
        P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' hPQ hUW t ht T.val hT =
      (c : ℂ) • coefficientThetaMap Q L W hLQ hWQ hdis' hfactor' ρ
        ((act) t) (moved_normalizer phi L n hL hn t ht) S.val hS := by
  obtain ⟨S, c, hS, hSm, hc⟩ := exists_normalized_comparison
    phi L n hL hn Ξ ρ hext t ht T hT m hm
  have hval : (A).val * T.val * (A).inv = (c : ℂ) • S.val := by
    have hh := congrArg Units.val hc
    change (A).val * T.val * (A).inv = ((c : ℂ) • (1 : Module.End ℂ V)) * S.val at hh
    simpa only [smul_mul_assoc, one_mul] using hh
  refine ⟨S, c, hS, hSm, hc, ?_⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  have hv := congrFun (CyclicLiftCoefficientCarrierR15.movedMap_apply
    phi L n hL hn Ξ ρ hext P U Q W hLP hUP hdis hfactor
    hLQ hWQ hdis' hfactor' hPQ hUW t ht T.val hT f) x
  rw [mapped_radical phi L n hL hn P U Q W hfactor hWQ hdis' hPQ hUW] at hv
  change _ = (c : ℂ) • S.val (RadicalAverageTranslationR14.theta W ((act) t) f.val x)
  rw [Representation.IntertwiningMap.toLinearMap_apply, hv]
  change ((A).val * T.val * (A).inv)
    (RadicalAverageTranslationR14.theta W ((act) t) f.val x) = _
  exact LinearMap.congr_fun hval (RadicalAverageTranslationR14.theta W ((act) t) f.val x)

end Feit.CyclicLiftTargetCoefficientR15
