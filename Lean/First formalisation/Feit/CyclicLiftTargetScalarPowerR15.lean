import Feit.CyclicLiftTargetCoefficientR15

/-! Original coefficient normalization forces the SAME comparison scalar to
have the corresponding finite power. Only actual coefficient units are
cancelled; no nonvanishing of the averaged operator is used. -/
noncomputable section
namespace Feit.CyclicLiftTargetScalarPowerR15
open CyclicLiftGeometryR14 (lift)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (action lowerHom sourceUnit)
open CyclicLiftInflatedSourceR14 (lowerAction source_lower_covariance)
open CyclicLiftCoefficientComparisonR15
open CarterCoefficientIntertwinerR15 CyclicIrreducibleExtension

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]
  (phi : MulAut G) (L : Subgroup G) (n : G)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set G))
  (Ξ : Representation ℂ (carrier phi L n) V) (ρ : Representation ℂ L V)
  (hext : ∀ l : L, Ξ (lowerHom phi L n l) = ρ l)

local notation "act" => action phi (lift phi n)
local notation "A" => sourceUnit phi L n Ξ
local notation "e" => lowerAction phi L n hL hn

include hext in
theorem moved_unit_pow (t : G) (T : (Module.End ℂ V)ˣ)
    (m : ℕ) (hm : t ^ m ∈ L)
    (hTm : T ^ m = ρ.asGroupHom ⟨t ^ m, hm⟩) :
    (movedUnit phi L n Ξ T) ^ m = ρ.asGroupHom ((e) ⟨t ^ m, hm⟩) := by
  unfold movedUnit
  rw [conj_pow, hTm]
  have hu : (A) * ρ.asGroupHom ⟨t ^ m, hm⟩ =
      ρ.asGroupHom ((e) ⟨t ^ m, hm⟩) * (A) := by
    apply Units.ext
    exact source_lower_covariance phi L n hL hn Ξ ρ hext ⟨t ^ m, hm⟩
  rw [hu, mul_assoc, mul_inv_cancel, mul_one]

variable [Representation.IsIrreducible ρ]

include hext in
theorem scalar_pow_eq_one (t : G) (T S : (Module.End ℂ V)ˣ)
    (m : ℕ) (hm : t ^ m ∈ L)
    (hTm : T ^ m = ρ.asGroupHom ⟨t ^ m, hm⟩)
    (hSm : S ^ m = ρ.asGroupHom ((e) ⟨t ^ m, hm⟩))
    (c : ℂˣ) (hc : movedUnit phi L n Ξ T = scalarUnit c * S) : c ^ m = 1 := by
  have hp : scalarUnit (c ^ m) * S ^ m = S ^ m := by
    calc
      _ = (scalarUnit c * S) ^ m := by
        rw [(scalarUnit_commute c S).mul_pow, map_pow]
      _ = (movedUnit phi L n Ξ T) ^ m := by rw [hc]
      _ = ρ.asGroupHom ((e) ⟨t ^ m, hm⟩) :=
        moved_unit_pow phi L n hL hn Ξ ρ hext t T m hm hTm
      _ = S ^ m := hSm.symm
  have hs : scalarUnit (V := V) (c ^ m) = 1 :=
    mul_right_cancel (hp.trans (one_mul (S ^ m)).symm)
  have hs' : scalarUnit (V := V) (c ^ m) = scalarUnit (1 : ℂˣ) := by
    simpa only [map_one] using hs
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L) ρ.asModule
  letI : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  apply Units.ext
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply smul_left_injective ℂ hv
  simpa only [scalarUnit_coe, LinearMap.smul_apply, Module.End.one_apply] using
    congrArg (fun z : (Module.End ℂ V)ˣ => (z : Module.End ℂ V) v) hs'

variable (P U Q W : Subgroup G)
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal]
  (hLQ : L ≤ Q) (hWQ : W ≤ Q) (hdis' : L ⊓ W = ⊥)
  (hfactor' : ∀ q : Q, ∃ l : L, ∃ w : W, (q : G) = l * w)
  [(W.subgroupOf Q).Normal]
  (hPQ : P.map (action phi (lift phi n)).toMonoidHom = Q)
  (hUW : ∀ x ∈ U, action phi (lift phi n) x ∈ W)
  (t : G) (ht : t ∈ Subgroup.normalizer (L : Set G))
  (T : (Module.End ℂ V)ˣ)
  (hT : ∀ (l : L) (v : V), T.val (ρ (inverseLeviAction L t ht l) v) = ρ l (T.val v))

include hPQ hUW in
theorem exists_normalized_target_root_scalar (m : ℕ) (hm : t ^ m ∈ L)
    (hTm : T ^ m = ρ.asGroupHom ⟨t ^ m, hm⟩) :
    ∃ S : (Module.End ℂ V)ˣ, ∃ c : ℂˣ,
      ∃ hS : ∀ (l : L) (v : V),
        S.val (ρ (inverseLeviAction L ((act) t) (moved_normalizer phi L n hL hn t ht) l) v) =
          ρ l (S.val v),
      c ^ m = 1 ∧
      S ^ m = ρ.asGroupHom ((e) ⟨t ^ m, hm⟩) ∧
      movedUnit phi L n Ξ T = scalarUnit c * S ∧
      CyclicLiftCoefficientCarrierR15.movedMap phi L n hL hn Ξ ρ hext
        P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor' hPQ hUW t ht T.val hT =
      (c : ℂ) • coefficientThetaMap Q L W hLQ hWQ hdis' hfactor' ρ
        ((act) t) (moved_normalizer phi L n hL hn t ht) S.val hS := by
  obtain ⟨S, c, hS, hSm, hc, hop⟩ :=
    CyclicLiftTargetCoefficientR15.exists_normalized_target_operator
      phi L n hL hn Ξ ρ hext P U Q W hLP hUP hdis hfactor
      hLQ hWQ hdis' hfactor' hPQ hUW t ht T hT m hm
  exact ⟨S, c, hS, scalar_pow_eq_one phi L n hL hn Ξ ρ hext t T S m hm hTm hSm c hc,
    hSm, hc, hop⟩

end Feit.CyclicLiftTargetScalarPowerR15
