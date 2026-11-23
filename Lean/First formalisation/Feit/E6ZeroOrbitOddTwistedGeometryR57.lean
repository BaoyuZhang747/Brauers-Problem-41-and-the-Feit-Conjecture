import Feit.E6ZeroOrbitRawUpperLangR57
import Feit.E6ZeroOrbitCoordinateMatchedR57
import Feit.E6ZeroSameBCyclicMatchedR56

/-! Original length-three odd twisted ZERO application.
The SAME upper selects s before one B-Lang witness and one lambda. Literal
inl transport supplies the cyclic subgroup, its field and prescribed power;
the original coordinate caller constructs one lower Y. The full actor comes
from the actual three-label orbit, not a fixed-branch all-Aut surrogate.
The upstream simply connected N, quotient S, upper alpha/X and covering Q
remain distinct. Model, series and cover applicability remain internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrbitOddTwistedGeometryR57
open scoped MatrixGroups
open AbelianTwoSemidirectGeometry E6ZeroOrbitUpperDescentR57
open E6ZeroOrbitCanonicalReturnR57 E6ZeroAmbientCyclicLineR55 E6ZeroOrbitCoordinateMatchedR57

variable {N D O P Q : Type} [Group N] [Group D] [Group O] [Group P]
  [Group Q] [Finite Q] [Group.IsPerfect Q] [Finite N] [Finite D] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (phi : O × P →* MulAut N) (action : O × P →* MulAut D)
  (q : N →* D) (hq : Function.Surjective q)
  (hqaction : ∀ e, q.comp (phi e).toMonoidHom = (action e).toMonoidHom.comp q)
  (chi : Irr N) (rho : Irr D) (htrace : ∀ n, rho (q n) = chi n)
  (hrational : chi.field = ⊥)
  (alpha : Irr (N ⋊[oddAction phi] O))
  (halpha : ∀ n, alpha (SemidirectProduct.inl n) = chi n)
  (X : CharacterExtensions (middleL phi) (middleCharacter phi alpha))
  (upper : CharacterExtensions (normalN action) (bottomCharacter action rho))
  (hvalues : ∀ a, upper.val (ambientQuotient phi action q hqaction a) = X.val a)

include phi action q hq hqaction chi rho htrace hrational alpha halpha X upper hvalues in
/-- One original phase, B-Lang witness and lower line give the prescribed cover pair. -/
theorem from_original_geometry
    {K L Z : Type*} [Field K] [Field L] [Finite K] [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m p : ℕ) [NeZero f] [NeZero p] [CharP L p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hK : Nat.card K = p ^ 2)
    (hf : f = m * 2 ^ e) (hk : Odd p) (hcop : Nat.Coprime 24 p)
    (coords : (O × P) ≃* Multiplicative (ZMod (2 * f)))
    (hfieldCoord : coords field = Multiplicative.ofAdd 1)
    (hgraphCoord : coords graph = Multiplicative.ofAdd (f : ZMod (2 * f)))
    (hreal : ∀ x, star (alpha x) = alpha x)
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL phi))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hm : Odd m)
    (hgraphField : characterField (fun x : involutionGroup phi graph =>
      X.val (x : Ambient phi)) ≤ (cyclotomicField (24 * p)))
    (hmiddle : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 * 2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (j : SL(2, K) × SL(2, L) →* D)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ x, i (j x) ∈ B)
    (hFj : ∀ x, F (i (j x)) = i (j x))
    (pi : Q →* D) (hpi : Function.Surjective pi)
    (hkerQ : pi.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = rho (pi q))
    (jAut : Ambient action →* MulAut D) (hjAut : Function.Injective jAut)
    (hconj : ∀ z x, SemidirectProduct.inl (jAut z x) =
      z * SemidirectProduct.inl x * z⁻¹)
    (delta : MulAut D) (labels : Fin 3 → Irr D)
    (hlabels : Function.Injective labels) (hzero : labels 0 = rho)
    (htransport : ∀ k : Fin 3, ∀ x, rho ((delta ^ (k : ℕ)) x) = labels k x)
    (hform : ∀ a : MulAut D, ∃ b : Ambient action, ∃ k : Fin 3,
      a = jAut b * delta ^ (k : ℕ))
    (lift : Ambient action →* MulAut Q)
    (hlift : ∀ z q, pi (lift z q) = jAut z (pi q))
    (hnoncomm : ¬ IsMulCommutative (normalN action))
    (hXE : X.val.field ≤ cyclotomicField (24 * 2 ^ e * p))
    (hSub : ∀ H : Subgroup (Ambient action), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ R : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      R.pair.alpha.field = cyclotomicField (24 * p) ∧ R.pair.alpha.degree = 1 := by
  have hUpperGraph : characterField (fun z : involutionGroup action graph =>
      upper.val (z : Ambient action)) ≤ cyclotomicField (24 * p) :=
    (graph_field_eq phi action q hqaction hq X.val upper.val hvalues graph).le.trans hgraphField
  obtain ⟨d,hd,a0,ha0,ha0order,lambda0,hval0,hfield0,s,hphase,b,hb,hLang,
    a,g,ha,hg,haorder,hgraphA,hgraphG,hdata,lambda,hval,hLambda,hroot,htransportLine,hLF,hLP⟩ :=
    E6ZeroOrbitRawUpperLangR57.odd_twisted_from_original_orbit
      phi action q hq hqaction chi rho htrace hrational alpha halpha X upper hvalues
      F tau i hi field graph hcompat hgraph houter f e m p hp hp5 hK hf hk hcop
      coords hfieldCoord hgraphCoord hreal hO hL hA hm hUpperGraph hmiddle
      hfixed B hgraphB hLangB htF j hker hjB hFj
  obtain ⟨hpow,hhA,hhgraph⟩ := hdata
  have hLS : lower action a ≤ normalN action := by
    rw [lower_eq_zpowers]
    exact Subgroup.zpowers_le.mpr rfl
  have hhL := E6ZeroSameBCyclicMatchedR56.centralizes_same_lower action a
    (sameLift action g field) hhA
  have hgL := E6ZeroSameBCyclicMatchedR56.graph_centralizes_same_lower action a graph hgraphA
  let c : lower action a := (generator action a ^ p) ^ (m * s.val)
  have hcval : (c : Ambient action) = SemidirectProduct.inl ((a ^ p) ^ (m * s.val)) := by
    change ((SemidirectProduct.inl a : Ambient action) ^ p) ^ (m * s.val) = _
    rw [map_pow, map_pow]
  have hpw : sameLift action g field ^ f = (c : Ambient action) * pureActor action graph := by
    rw [hcval]
    exact hpow
  have hcGamma : Commute (c : Ambient action) (pureActor action graph) :=
    Subgroup.mem_centralizer_iff.mp hgL c c.property
  have htE := E6ZeroNeutralPhaseCallersR55.standardPhase_mem e s
    (cyclotomicField (24 * 2 ^ e * p))
    (cyclotomicField_le_of_dvd (dvd_mul_right (24 * 2 ^ e) p))
  have hrho : rho.field ≤ cyclotomicField (24 * p) := by
    rw [normal_field_eq q hq chi rho htrace, hrational]
    exact bot_le
  have hval : (fun z => upper.val z) ∘ ambientQuotient phi action q hqaction =
      (fun z => X.val z) := funext hvalues
  have hfield := characterField_comp_eq_of_surjective (fun z => upper.val z)
    (ambientQuotient phi action q hqaction) (ambientQuotient_surjective phi action q hqaction hq)
  rw [hval] at hfield
  have hUpperE : upper.val.field ≤ cyclotomicField (24 * 2 ^ e * p) :=
    hfield.symm.le.trans hXE
  have hfieldOrder : orderOf field = 2*f := by
    rw [← coords.orderOf_eq field,hfieldCoord]
    exact ZMod.addOrderOf_one (2*f)
  have hfieldPower : field ^ (2*f) = 1 := by
    simpa only [hfieldOrder] using pow_orderOf_eq_one field
  have hfg := E6ZeroRawCoordinateLangPowerR56.twisted_outer_power f coords field graph
    hfieldCoord hgraphCoord
  have hgamma2 : graph ^ 2 = 1 := by
    rw [← hfg, ← pow_mul, Nat.mul_comm f 2]
    exact hfieldPower
  have hgraph2 : (E6ZeroOrbitCoordinateMatchedR57.pureActor action graph) ^ 2 = 1 := by
    change (SemidirectProduct.inr graph : Ambient action) ^ 2 = 1
    rw [← map_pow,hgamma2,map_one]
  obtain ⟨Y,hY,hYgen,hGamma,hYgamma,R,hRF,hRD⟩ :=
    E6ZeroOrbitCoordinateMatchedR57.twisted_from_coordinates action
      rho upper pi hpi hkerQ chiQ hinflate jAut hjAut hconj delta labels hlabels hzero
      htransport hform lift hlift (lower action a) hLS hnoncomm f coords field hfieldCoord g
      (pureActor action graph) c hhL hgraph2 hcGamma hpw
      (line action a lambda) (cyclotomicField (24 * p)) (cyclotomicField (24 * 2 ^ e * p))
      (CyclicNormGeneratorLift.base_le e) (CyclicNormGeneratorLift.ambient_le e) hLF
      (E6ZeroNeutralPhaseCallersR55.standardPhase e s) htE hLP hrho hUpperE
      hA hSub hBB hBU (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
      (CyclicNormGeneratorLift.generator_generates e (by decide : 4 ∣ 24) hk hcop) hphase
  exact ⟨R,hRF,hRD⟩

end Feit.E6ZeroOrbitOddTwistedGeometryR57
