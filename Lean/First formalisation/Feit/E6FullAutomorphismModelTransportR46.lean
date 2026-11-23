import Feit.E6SameUpperFullActorR44
import Feit.IntegralReduction

/-! E6 full automorphism group endpoints. The actual full natural action
on the centre quotient and its same lift force the character stabilizer to
be ALL Aut(N), using faithful descent for perfect N. Coefficient-field
models already constructed on that stabilizer then transport literally to
Aut(N). This preserves the original model and inner character. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.E6FullAutomorphismModelTransportR46

variable {N Q A : Type} [Group N] [Group Q] [Group A]

/-- The e/lift data is constructed by the original upper-character theorem;
this result adds the full-Aut(N) equality from the actual natural action. -/
theorem original_stabilizer_top [Group.IsPerfect N]
    (pi : N →* Q) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N)
    (j : A →* MulAut Q) (hjsurj : Function.Surjective j)
    (lift : A →* MulAut N) (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (e : A ≃* chiN.automorphismStabilizer)
    (he : ∀ a, (e a : MulAut N) = lift a) :
    chiN.automorphismStabilizer = ⊤ := by
  let d := CenterQuotientAutomorphisms.automorphismHom pi hpi hker
  have hd : Function.Injective d :=
    CenterQuotientAutomorphisms.automorphismHom_injective pi hpi hker
  have hdlift (a : A) : d (lift a) = j a := by
    apply MulEquiv.ext
    intro q
    obtain ⟨n,rfl⟩ := hpi q
    exact (CenterQuotientAutomorphisms.automorphismHom_projection
      pi hpi hker (lift a) n).trans (hlift a n)
  apply top_unique
  intro b _
  obtain ⟨a,ha⟩ := hjsurj (d b)
  have hl : lift a = b := hd ((hdlift a).trans ha)
  have hm := (e a).property
  rw [he, hl] at hm
  exact hm

/-- The canonical identification of the now-proved full stabilizer. -/
def fullGroupEquiv (chiN : OrdinaryIrreducibleCharacter N)
    (hfull : chiN.automorphismStabilizer = ⊤) :
    chiN.automorphismStabilizer ≃* MulAut N :=
  (MulEquiv.subgroupCongr hfull).trans Subgroup.topEquiv

def fullGroupModel {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (chiN : OrdinaryIrreducibleCharacter N)
    (hfull : chiN.automorphismStabilizer = ⊤)
    (R : Representation K chiN.automorphismStabilizer V) :
    Representation K (MulAut N) V :=
  R.comp (fullGroupEquiv chiN hfull).symm.toMonoidHom

/-- Literal model transport, including the original inner character and
identical character field. Used after the preceding native equality. -/
theorem model_on_full_automorphism_group {K V : Type*} [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (chiN : OrdinaryIrreducibleCharacter N)
    (hfull : chiN.automorphismStabilizer = ⊤)
    (R : Representation K chiN.automorphismStabilizer V)
    (Xi : OrdinaryIrreducibleCharacter chiN.automorphismStabilizer)
    (hmodel : Xi.character =
      (IntegralReduction.baseChange (O := K) (k := ℂ) R).character)
    (hinner : ∀ n, Xi.character ⟨MulAut.conj n,
      chiN.inner_le_automorphismStabilizer ⟨n,rfl⟩⟩ = chiN.character n) :
    ∃ Y : OrdinaryIrreducibleCharacter (MulAut N),
      Y.field = Xi.field ∧
      Y.character = (IntegralReduction.baseChange (O := K) (k := ℂ)
        (fullGroupModel chiN hfull R)).character ∧
      ∀ n, Y.character (MulAut.conj n) = chiN.character n := by
  let e := fullGroupEquiv chiN hfull
  let Y := Xi.pullback e.symm.toMonoidHom e.symm.surjective
  refine ⟨Y, Xi.pullback_field e.symm.toMonoidHom e.symm.surjective, ?_, ?_⟩
  · funext a
    change Xi.character (e.symm a) =
      (IntegralReduction.baseChange (O := K) (k := ℂ) R).character (e.symm a)
    exact congrFun hmodel (e.symm a)
  · intro n
    change Xi.character (e.symm (MulAut.conj n)) = chiN.character n
    have he : e.symm (MulAut.conj n) = ⟨MulAut.conj n,
        chiN.inner_le_automorphismStabilizer ⟨n,rfl⟩⟩ := by
      apply Subtype.ext
      rfl
    rw [he]
    exact hinner n

end Feit.E6FullAutomorphismModelTransportR46
