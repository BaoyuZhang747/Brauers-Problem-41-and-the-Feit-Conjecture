import Feit.E6TwistedAntiFixedApplicationR54
import Feit.CyclicPairSwapActionR20

/-! The actual unequal ANTI label pair has the square cyclic actor.
Only the original injective character dictionary, normal invariance and
generator swap are inputs. Full transport and the full prescribed-character
stabilizer are derived. The same square inclusion transports the actual
conjugation map, so no all-automorphism surjectivity is asserted for it. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedAntiUnequalActorR54
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {G I : Type*} [Group G] (phi : MulAut G) (htwo : 2 ∣ orderOf phi)
  (S : Subgroup G) (actor : Ambient phi →* MulAut S)
  (characters : (I × I) → S → ℂ)
  (hnormal : ∀ (g : G) (p : I × I) (s : S),
    characters p (actor (SemidirectProduct.inl g) s) = characters p s)
  (hswap : ∀ (i j : I) (s : S),
    characters (j,i) (actor (generatorElement phi) s) = characters (i,j) s)

local notation "labels" => CyclicPairSwapActionR20.action I phi htwo

private def compatible : Subgroup (Ambient phi) where
  carrier := {a | ∀ (p : I × I) (s : S),
    characters (labels a p) (actor a s) = characters p s}
  one_mem' := by intro p s; simp only [map_one]; rfl
  mul_mem' := by
    intro a b ha hb p s
    simp only [map_mul, Equiv.Perm.mul_apply, MulAut.mul_apply]
    exact (ha (labels b p) (actor b s)).trans (hb p s)
  inv_mem' := by
    intro a ha p s
    have h := ha (labels a⁻¹ p) (actor a⁻¹ s)
    simpa using h.symm

include hnormal hswap in
/-- Generator covariance gives transport for every actual ambient actor. -/
theorem character_transport (a : Ambient phi) (p : I × I) (s : S) :
    characters (labels a p) (actor a s) = characters p s := by
  have hn (g : G) : SemidirectProduct.inl g ∈
      compatible phi htwo S actor characters := by
    intro p s
    change characters (labels (SemidirectProduct.inl g) p)
      (actor (SemidirectProduct.inl g) s) = _
    rw [CyclicPairSwapActionR20.action_inl]
    exact hnormal g p s
  have hg : generatorElement phi ∈ compatible phi htwo S actor characters := by
    rintro ⟨i,j⟩ s
    change characters (labels (generatorElement phi) (i,j))
      (actor (generatorElement phi) s) = _
    rw [CyclicPairSwapActionR20.action_generator]
    exact hswap i j s
  obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp a.right.property
  have he : a = SemidirectProduct.inl a.left * generatorElement phi ^ z := by
    calc
      a = SemidirectProduct.inl a.left * SemidirectProduct.inr a.right :=
        (SemidirectProduct.inl_left_mul_inr_right a).symm
      _ = _ := by
        have hz' : generatorAut phi ^ z = a.right := Subtype.ext hz
        rw [← hz', map_zpow]
        rfl
  have hm : a ∈ compatible phi htwo S actor characters := by
    rw [he]
    exact (compatible phi htwo S actor characters).mul_mem (hn a.left)
      ((compatible phi htwo S actor characters).zpow_mem hg z)
  exact hm p s

include htwo hnormal hswap in
theorem character_fixed_iff_square
    (hinjective : Function.Injective characters) (i j : I) (hne : i ≠ j)
    (a : Ambient phi) :
    (∀ s, characters (i,j) (actor a s) = characters (i,j) s) ↔
      a ∈ CyclicSquareAmbientR19.squareSubgroup phi := by
  have hiff : (∀ s, characters (i,j) (actor a s) = characters (i,j) s) ↔
      labels a (i,j) = (i,j) := by
    constructor
    · intro h
      apply hinjective
      funext y
      obtain ⟨s,rfl⟩ := (actor a).surjective y
      exact (character_transport phi htwo S actor characters hnormal hswap a (i,j) s).trans
        (h s).symm
    · intro h s
      simpa only [h] using
        character_transport phi htwo S actor characters hnormal hswap a (i,j) s
  exact hiff.trans (CyclicPairSwapActionR20.fixed_iff_square I phi htwo i j hne a)

def squareActor : Ambient (phi ^ 2) →* MulAut S :=
  actor.comp (CyclicSquareAmbientR19.inclusion phi)

theorem squareActor_injective (hactor : Function.Injective actor) :
    Function.Injective (squareActor phi S actor) :=
  hactor.comp (CyclicSquareAmbientR19.inclusion_injective phi)

include htwo hnormal hswap in
/-- The square actor has exactly the SAME prescribed character's full
automorphism stabilizer. No stabilizer equality is an input. -/
theorem squareActor_range (hactorSurj : Function.Surjective actor)
    (hinjective : Function.Injective characters) (i j : I) (hne : i ≠ j)
    (rho : OrdinaryIrreducibleCharacter S)
    (hlabel : characters (i,j) = rho.character) :
    (squareActor phi S actor).range = rho.automorphismStabilizer := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    have h := (character_fixed_iff_square phi htwo S actor characters hnormal hswap
      hinjective i j hne (CyclicSquareAmbientR19.inclusion phi b)).mpr ⟨b,rfl⟩
    simpa only [OrdinaryIrreducibleCharacter.mem_automorphismStabilizer,
      squareActor, MonoidHom.comp_apply, hlabel] using h
  · intro ha
    obtain ⟨b,rfl⟩ := hactorSurj a
    have hb : b ∈ CyclicSquareAmbientR19.squareSubgroup phi :=
      (character_fixed_iff_square phi htwo S actor characters hnormal hswap
        hinjective i j hne b).mp (by simpa only [OrdinaryIrreducibleCharacter.mem_automorphismStabilizer, hlabel] using ha)
    obtain ⟨c,hc⟩ := hb
    exact ⟨c,congrArg actor hc⟩

theorem squareActor_conjugation
    (hconj : ∀ a s, SemidirectProduct.inl ((actor a s : S) : G) =
      a * SemidirectProduct.inl (s : G) * a⁻¹)
    (a : Ambient (phi ^ 2)) (s : S) :
    SemidirectProduct.inl ((squareActor phi S actor a s : S) : G) =
      a * SemidirectProduct.inl (s : G) * a⁻¹ := by
  apply CyclicSquareAmbientR19.inclusion_injective phi
  simpa only [squareActor, MonoidHom.comp_apply, map_mul, map_inv,
    CyclicSquareAmbientR19.inclusion_inl] using
    hconj (CyclicSquareAmbientR19.inclusion phi a) s

end Feit.E6TwistedAntiUnequalActorR54
