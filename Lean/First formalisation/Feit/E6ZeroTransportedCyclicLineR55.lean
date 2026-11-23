import Feit.E6ZeroLangGeometryR55
import Feit.E6CyclicSubgroupR38

/-! EZ6-3/5: attach the original cyclic character to the SAME generator
conjugated by the selected Lang witness. The values agree on every
corresponding point, not merely in their character fields. The actual
finite torus, fixed-locus embedding and Lang witness remain internal
geometric data. No carrier or matched-pair conclusion is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroTransportedCyclicLineR55

variable {N X : Type*} [Group N] [Group X]

/-- Equality at the literal cyclic generators determines all transported
values, including powers with negative exponent. -/
theorem same_conjugate_value
    (i : N →* X) (hi : Function.Injective i) (b : X) (a0 a : N)
    (ha : i a = b * i a0 * b⁻¹)
    (lambda0 : Subgroup.zpowers a0 →* ℂˣ)
    (lambda : Subgroup.zpowers a →* ℂˣ)
    (hvalue : lambda ⟨a, Subgroup.mem_zpowers a⟩ =
      lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩)
    (x0 : Subgroup.zpowers a0) (x : Subgroup.zpowers a)
    (hx : i (x : N) = b * i (x0 : N) * b⁻¹) :
    lambda x = lambda0 x0 := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x0.property
  have hx0 : x0 = (⟨a0, Subgroup.mem_zpowers a0⟩ : Subgroup.zpowers a0) ^ k :=
    Subtype.ext hk.symm
  have hxa : x = (⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) ^ k := by
    apply Subtype.ext
    apply hi
    change i (x : N) = i (a ^ k)
    change i a = (MulAut.conj b) (i a0) at ha
    change i (x : N) = (MulAut.conj b) (i (x0 : N)) at hx
    calc
      i (x : N) = (MulAut.conj b) (i (x0 : N)) := hx
      _ = (MulAut.conj b) (i (a0 ^ k)) :=
        congrArg (fun z : N => (MulAut.conj b) (i z)) hk.symm
      _ = i (a ^ k) := by rw [map_zpow, map_zpow, map_zpow, ha]
  rw [hxa, hx0, map_zpow, map_zpow, hvalue]

/-- The retained prescribed-line constructor gives a line on the actual
conjugated cyclic subgroup. Its full value equality identifies it with
the original transported line. -/
theorem exists_transported_line
    (i : N →* X) (hi : Function.Injective i) (b : X) (a0 a : N)
    (ha : i a = b * i a0 * b⁻¹)
    (n : ℕ) (hn : 0 < n) (horder : orderOf a0 = n)
    (lambda0 : Subgroup.zpowers a0 →* ℂˣ)
    (hvalue0 : lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩ =
      CyclicComplexPairingR3.complexRoot n) :
    ∃ lambda : Subgroup.zpowers a →* ℂˣ,
      lambda ⟨a, Subgroup.mem_zpowers a⟩ = CyclicComplexPairingR3.complexRoot n ∧
      characterField (fun x => (lambda x : ℂ)) = cyclotomicField n ∧
      ∀ (x0 : Subgroup.zpowers a0) (x : Subgroup.zpowers a),
        i (x : N) = b * i (x0 : N) * b⁻¹ → lambda x = lambda0 x0 := by
  have horderA : orderOf a = n := by
    calc
      orderOf a = orderOf (i a) := (orderOf_injective i hi a).symm
      _ = orderOf ((MulAut.conj b) (i a0)) := congrArg orderOf ha
      _ = orderOf (i a0) := orderOf_injective (MulAut.conj b).toMonoidHom
        (MulAut.conj b).injective (i a0)
      _ = n := (orderOf_injective i hi a0).trans horder
  obtain ⟨lambda, hvalue, hfield⟩ :=
    E6CyclicSubgroupR38.prescribed_line a n hn horderA
  refine ⟨lambda, hvalue, hfield, ?_⟩
  intro x0 x hx
  exact same_conjugate_value i hi b a0 a ha lambda0 lambda
    (hvalue.trans hvalue0.symm) x0 x hx

/-- One Lang witness produces the actual conjugated cyclic subgroup,
its transported character, and the commuting lift together. The power
retains the original right coordinate phi^f. -/
theorem exists_same_witness_line
    {Q : Type*} [Group Q]
    (F tau : X →* X) (action : Q →* MulAut N)
    (i : N →* X) (hi : Function.Injective i) (phi gamma : Q)
    (hcompat : ∀ n, i (action phi n) = F (i n))
    (hgraph : ∀ n, i (action gamma n) = tau (i n))
    (houter : Commute phi gamma) (f : ℕ)
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (a0 : N) (hFa : F (i a0) = i a0) (hta : tau (i a0) = i a0)
    (k : ℕ) (b : X)
    (hLang : b⁻¹ * F^[f] b = (i (a0 ^ k))⁻¹)
    (htb : tau b = b) (htF : ∀ x, tau (F x) = F (tau x))
    (n : ℕ) (hn : 0 < n) (horder : orderOf a0 = n)
    (lambda0 : Subgroup.zpowers a0 →* ℂˣ)
    (hvalue0 : lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩ =
      CyclicComplexPairingR3.complexRoot n) :
    ∃ a g : N,
      i a = b * i a0 * b⁻¹ ∧
      i g = LangNormCarrier.lift F b ∧
      orderOf a = orderOf a0 ∧
      action gamma a = a ∧ action gamma g = g ∧
      (let h : N ⋊[action] Q := ⟨g,phi⟩
       h ^ f = SemidirectProduct.inl (a ^ k) * SemidirectProduct.inr (phi ^ f) ∧
       Commute h (SemidirectProduct.inl a) ∧
       Commute h (SemidirectProduct.inr gamma)) ∧
      ∃ lambda : Subgroup.zpowers a →* ℂˣ,
        lambda ⟨a, Subgroup.mem_zpowers a⟩ = CyclicComplexPairingR3.complexRoot n ∧
        characterField (fun x => (lambda x : ℂ)) = cyclotomicField n ∧
        ∀ (x0 : Subgroup.zpowers a0) (x : Subgroup.zpowers a),
          i (x : N) = b * i (x0 : N) * b⁻¹ → lambda x = lambda0 x0 := by
  obtain ⟨a,g,ha,hg,ho,hga,hgg,hpower,hcomm,houterComm⟩ :=
    E6ZeroLangGeometryR55.exists_same_witness F tau action i hi phi gamma
      hcompat hgraph houter f hfixed a0 hFa hta k b hLang htb htF
  refine ⟨a,g,ha,hg,ho,hga,hgg,⟨hpower,hcomm,houterComm⟩,?_⟩
  exact exists_transported_line i hi b a0 a ha n hn horder lambda0 hvalue0

end Feit.E6ZeroTransportedCyclicLineR55
