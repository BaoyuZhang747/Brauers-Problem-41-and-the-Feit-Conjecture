import Feit.E6ZeroFixedRawUpperLangR56
import Feit.E6ZeroSameBCyclicMatchedR56
import Feit.E6ZeroSimpleImageFromRawR55

/-! Original diagonal-fixed characteristic-two split/twisted E6 application from point-group geometry.
Select the phase once from the prescribed rho/alpha/X, then retain its SAME
b,a,g,lambda. The actual central quotient on the SAME B supplies a fixed
preimage and hence membership in S; the actual torus connecting square supplies
the diagonal cover. The original coordinate caller constructs one lower Y.
No raw Lang/cyclic-line/phase/ambient-cover outcome is supplied independently.
Pinned group/series/CE/cover and exact structural source applicability remain
internal. This is two original branches, not an exhaustive E6 family theorem. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroTwoOriginalGeometryR56
open scoped MatrixGroups
open AbelianTwoSemidirectGeometry E6LiteralNormalRestrictionR44
open E6ZeroFixedCharacterActorR55 E6ZeroFixedSameLineR55

variable {Q D O P : Type} [Group Q] [Group D] [Group O] [Group P]
  [Finite Q] [Group.IsPerfect Q] [Finite D] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (S : Subgroup D) [S.Normal] (action : O × P →* MulAut D)
  (pi : Q →* S) (hpi : Function.Surjective pi)
  (hkerQ : pi.ker = Subgroup.center Q)
  (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)
  (rho : CharacterExtensions S (Irr.ofOrdinary (simpleCharacter S pi hpi hkerQ chi hcentral)))
  (hrational : rho.val.field = ⊥)
  (alpha : Irr (D ⋊[oddAction action] O))
  (halpha : ∀ d : D, alpha (SemidirectProduct.inl d) = rho.val d)
  (X : CharacterExtensions (middleL action) (middleCharacter action alpha))

include S action pi hpi hkerQ chi hcentral rho hrational alpha halpha X in
/-- SAME original covering character, finite generator, phase, Lang witness and line. -/
theorem two_split_from_original_geometry
    {Z : Type*} [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m : ℕ) [NeZero f]
    (hf : f = m * 2 ^ e)
    (coords : (O × P) ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hfieldCoord : coords field = (Multiplicative.ofAdd 1, 1))
    (hreal : ∀ x, star (alpha x) = alpha x)
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL action))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hpower : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (u t : D) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hcomm : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hFu : F (i u) = i u) (hFt : F (i t) = i t)
    (hgraphCoord : coords graph = (1,Multiplicative.ofAdd 1))
    (jAut : Ambient action →* MulAut S) (hjAut : Function.Injective jAut)
    (hjAutSurj : Function.Surjective jAut)
    (hconj : ∀ z x, SemidirectProduct.inl ((jAut z x : S) : D) =
      z * SemidirectProduct.inl (x : D) * z⁻¹)
    (lift : Ambient action →* MulAut Q)
    (hlift : ∀ z q, pi (lift z q) = jAut z (pi q))
    (hXE : X.val.field ≤ cyclotomicField (24 * 2 ^ e * 1))
    (hgraphField : (literalInvolutionRestriction action rho.val
      (SourceAbelianTwoTheoremR2.sameOriginalExtension action rho.val alpha X halpha)
      graph).field ≤ cyclotomicField (24*1))
    (hSub : ∀ H : Subgroup (Ambient action), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chi.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chi.automorphismStabilizer, BrauerRealisationInput U)
    {G : Type*} [Group G] (Fsc tauSc : G →* G) (piG : G →* Z)
    (hpiF : ∀ x, piG (Fsc x) = F (piG x)) (Bsc Tsc : Subgroup G)
    (hB : Bsc.map piG = B) (hFBsc : ∀ x ∈ Bsc, Fsc x ∈ Bsc)
    (htBsc : ∀ x ∈ Bsc, tauSc x = x)
    (hkerG : ∀ x, piG x = 1 → x ∈ Tsc)
    (hcube : ∀ x, piG x = 1 → x ^ 3 = 1)
    (h2primary : ∀ x, x ∈ Bsc → x ∈ Tsc → ∃ n : ℕ, x ^ (2 ^ n) = 1)
    (hSmodel : (((E6ZeroSameBSimpleLiftR55.splitFixed Fsc f).map piG).comap i) = S)
    (Delta : Subgroup D) [IsMulCommutative Delta]
    (hcentralB : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    {T C : Type*} [Group T] [Finite T] [Group C]
    (boundary : D →* C) (torus : T →* D) (connecting : T →* C)
    (hkerS : boundary.ker = S) (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (threeSylow : Sylow 3 T) (hDelta : (threeSylow : Subgroup T).map torus = Delta)
    (hnoncomm : ¬ IsMulCommutative (embedded action S))
    (hfieldDelta : ∀ d ∈ Delta, action field d = d ^ 2)
    (hgraphDelta : ∀ d ∈ Delta, action graph d = d⁻¹) :
    ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      P.pair.alpha.field = cyclotomicField (24*1) ∧ P.pair.alpha.degree = 1 := by
  obtain ⟨ha0order,lambda0,hval0,hfield0,s,hphase,b,hb,hLang,
    a,g,ha,hg,haorder,hgraphA,hgraphG,hdata,lambda,hval,hLambda,hroot,htransport,hLF,hLP⟩ :=
    E6ZeroFixedRawUpperLangR56.two_split_from_original_fixed S action pi hpi hkerQ
      chi hcentral rho hrational alpha halpha X F tau i hi field graph hcompat hgraph houter
      f e m hf coords hfieldCoord hreal hO hL hA hpower
      hfixed B hgraphB hLangB htF u t hu ht hcomm huB htB hFu hFt
  obtain ⟨hpow,hhA,hhgraph⟩ := hdata
  have ha0B : i (u*t) ∈ B := by
    rw [map_mul]
    exact B.mul_mem huB htB
  have ha0F : F (i (u*t)) = i (u*t) := by
    simp only [map_mul, hFu, hFt]
  have ha0map : i (u*t) ∈ Bsc.map piG := by simpa only [hB] using ha0B
  have hbmap : b ∈ Bsc.map piG := by simpa only [hB] using hb
  have hLs := (E6ZeroSimpleImageFromRawR55.from_same_raw_generator
    Fsc tauSc F piG hpiF Bsc Tsc hFBsc htBsc hkerG hcube h2primary i (u*t) ha0map
    ha0F (1 * (m * s.val)) f b hbmap hLang a ha action).1
  have haS : a ∈ S := by
    have hm : (SemidirectProduct.inl a : Ambient action) ∈ embedded action S := by
      simpa only [hSmodel, E6ZeroAmbientCyclicLineR55.generator_value, embedded] using
        hLs (E6ZeroAmbientCyclicLineR55.generator action a).property
    obtain ⟨aS,haS,he⟩ := Subgroup.mem_map.mp hm
    exact SemidirectProduct.inl_injective he ▸ haS
  have hFB : ∀ z ∈ B, F z ∈ B := by
    intro z hz
    rw [← hB] at hz ⊢
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hz
    rw [← hpiF]
    exact Subgroup.mem_map.mpr ⟨Fsc x,hFBsc x hx,rfl⟩
  have htE := E6ZeroNeutralPhaseCallersR55.standardPhase_mem e s
    (cyclotomicField (24 * 2 ^ e * 1))
    (cyclotomicField_le_of_dvd (dvd_mul_right (24 * 2 ^ e) 1))
  have hgr := E6ZeroFixedCanonicalReturnR56.canonical_graph_return_one S action pi hpi hkerQ
    chi hcentral rho hrational alpha halpha X (cyclotomicField (24*1))
    ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e)) hA
    (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1)) graph hgraphField
  have hgraphReturn := hgr ⟨SemidirectProduct.inr graph,
    (show SemidirectProduct.inr graph ∈ involutionGroup action graph from
      Subgroup.mem_zpowers graph)⟩
  exact E6ZeroSameBCyclicMatchedR56.split_from_same_B S action pi hpi hkerQ chi hcentral
    rho hrational alpha halpha X jAut hjAut hjAutSurj hconj lift hlift F i hi B hFB Delta
    hcentralB hinter (u*t) a g b ha0B hb ha hg haS boundary torus connecting hkerS hnaturality
    honto hcard threeSylow hDelta hnoncomm field graph 2 hfieldDelta hgraphDelta hgraphA
    hhA 1 (m*s.val) f coords hgraphCoord hfieldCoord hhgraph hpow lambda
    (cyclotomicField (24*1)) (cyclotomicField (24*2^e*1))
    (CyclicNormGeneratorLift.base_le e) (CyclicNormGeneratorLift.ambient_le e) hLambda
    (E6ZeroNeutralPhaseCallersR55.standardPhase e s) htE hroot hXE hA hSub hBB hBU
    (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
    (CyclicNormGeneratorLift.generator_generates e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
    hphase hgraphReturn


include S action pi hpi hkerQ chi hcentral rho hrational alpha halpha X in
/-- SAME original covering character, finite generator, phase, Lang witness and line. -/
theorem two_twisted_from_original_geometry
    {Z : Type*} [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m : ℕ) [NeZero f]
    (hf : f = m * 2 ^ e)
    (coords : (O × P) ≃* Multiplicative (ZMod (2*f)))
    (hfieldCoord : coords field = Multiplicative.ofAdd 1)
    (hreal : ∀ x, star (alpha x) = alpha x)
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL action))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hm : Odd m)
    (hmiddle : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 * 2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (u t : D) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hcomm : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hFu : F (i u) = i u) (hFt : F (i t) = i t)
    (hgraphCoord : coords graph = Multiplicative.ofAdd (f : ZMod (2*f)))
    (jAut : Ambient action →* MulAut S) (hjAut : Function.Injective jAut)
    (hjAutSurj : Function.Surjective jAut)
    (hconj : ∀ z x, SemidirectProduct.inl ((jAut z x : S) : D) =
      z * SemidirectProduct.inl (x : D) * z⁻¹)
    (lift : Ambient action →* MulAut Q)
    (hlift : ∀ z q, pi (lift z q) = jAut z (pi q))
    (hXE : X.val.field ≤ cyclotomicField (24 * 2 ^ e * 1))
    (hgraphField : (literalInvolutionRestriction action rho.val
      (SourceAbelianTwoTheoremR2.sameOriginalExtension action rho.val alpha X halpha)
      graph).field ≤ cyclotomicField (24*1))
    (hSub : ∀ H : Subgroup (Ambient action), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chi.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chi.automorphismStabilizer, BrauerRealisationInput U)
    {G : Type*} [Group G] (Fsc tauSc : G →* G) (piG : G →* Z)
    (hpiF : ∀ x, piG (Fsc x) = F (piG x)) (Bsc Tsc : Subgroup G)
    (hB : Bsc.map piG = B) (hFBsc : ∀ x ∈ Bsc, Fsc x ∈ Bsc)
    (htBsc : ∀ x ∈ Bsc, tauSc x = x)
    (hkerG : ∀ x, piG x = 1 → x ∈ Tsc)
    (hcube : ∀ x, piG x = 1 → x ^ 3 = 1)
    (h2primary : ∀ x, x ∈ Bsc → x ∈ Tsc → ∃ n : ℕ, x ^ (2 ^ n) = 1)
    (hSmodel : (((E6ZeroSameBSimpleLiftR55.twistedFixed Fsc tauSc f).map piG).comap i) = S)
    (Delta : Subgroup D) [IsMulCommutative Delta]
    (hcentralB : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    {T C : Type*} [Group T] [Finite T] [Group C]
    (boundary : D →* C) (torus : T →* D) (connecting : T →* C)
    (hkerS : boundary.ker = S) (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (threeSylow : Sylow 3 T) (hDelta : (threeSylow : Subgroup T).map torus = Delta)
    (hnoncomm : ¬ IsMulCommutative (embedded action S))
    (hfieldDelta : ∀ d ∈ Delta, action field d = d ^ 2)
    (hgraphDelta : ∀ d ∈ Delta, action graph d = d⁻¹) :
    ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      P.pair.alpha.field = cyclotomicField (24*1) ∧ P.pair.alpha.degree = 1 := by
  obtain ⟨ha0order,lambda0,hval0,hfield0,s,hphase,b,hb,hLang,
    a,g,ha,hg,haorder,hgraphA,hgraphG,hdata,lambda,hval,hLambda,hroot,htransport,hLF,hLP⟩ :=
    E6ZeroFixedRawUpperLangR56.two_twisted_from_original_fixed S action pi hpi hkerQ
      chi hcentral rho hrational alpha halpha X F tau i hi field graph hcompat hgraph houter
      f e m hf coords hfieldCoord hgraphCoord hreal hO hL hA
      hm hgraphField hmiddle hfixed B hgraphB hLangB htF u t hu ht hcomm huB htB hFu hFt
  obtain ⟨hpow,hhA,hhgraph⟩ := hdata
  have ha0B : i (u*t) ∈ B := by
    rw [map_mul]
    exact B.mul_mem huB htB
  have ha0F : F (i (u*t)) = i (u*t) := by
    simp only [map_mul, hFu, hFt]
  have ha0map : i (u*t) ∈ Bsc.map piG := by simpa only [hB] using ha0B
  have hbmap : b ∈ Bsc.map piG := by simpa only [hB] using hb
  have hLs := (E6ZeroSimpleImageFromRawR55.from_same_raw_generator
    Fsc tauSc F piG hpiF Bsc Tsc hFBsc htBsc hkerG hcube h2primary i (u*t) ha0map
    ha0F (1 * (m * s.val)) f b hbmap hLang a ha action).2
  have haS : a ∈ S := by
    have hm : (SemidirectProduct.inl a : Ambient action) ∈ embedded action S := by
      simpa only [hSmodel, E6ZeroAmbientCyclicLineR55.generator_value, embedded] using
        hLs (E6ZeroAmbientCyclicLineR55.generator action a).property
    obtain ⟨aS,haS,he⟩ := Subgroup.mem_map.mp hm
    exact SemidirectProduct.inl_injective he ▸ haS
  have hFB : ∀ z ∈ B, F z ∈ B := by
    intro z hz
    rw [← hB] at hz ⊢
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hz
    rw [← hpiF]
    exact Subgroup.mem_map.mpr ⟨Fsc x,hFBsc x hx,rfl⟩
  have htE := E6ZeroNeutralPhaseCallersR55.standardPhase_mem e s
    (cyclotomicField (24 * 2 ^ e * 1))
    (cyclotomicField_le_of_dvd (dvd_mul_right (24 * 2 ^ e) 1))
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
  have hgraph2 : (E6ZeroFixedCoordinateMatchedR55.pureActor action graph) ^ 2 = 1 := by
    change (SemidirectProduct.inr graph : Ambient action) ^ 2 = 1
    rw [← map_pow,hgamma2,map_one]
  exact E6ZeroSameBCyclicMatchedR56.twisted_from_same_B S action pi hpi hkerQ chi hcentral
    rho hrational alpha halpha X jAut hjAut hjAutSurj hconj lift hlift F i hi B hFB Delta
    hcentralB hinter (u*t) a g b ha0B hb ha hg haS boundary torus connecting hkerS hnaturality
    honto hcard threeSylow hDelta hnoncomm field graph 2 hfieldDelta hgraphDelta hgraphA
    hhA 1 (m*s.val) f coords hfieldCoord hgraph2 hpow lambda
    (cyclotomicField (24*1)) (cyclotomicField (24*2^e*1))
    (CyclicNormGeneratorLift.base_le e) (CyclicNormGeneratorLift.ambient_le e) hLambda
    (E6ZeroNeutralPhaseCallersR55.standardPhase e s) htE hroot hXE hA hSub hBB hBU
    (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
    (CyclicNormGeneratorLift.generator_generates e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
    hphase

end Feit.E6ZeroTwoOriginalGeometryR56
