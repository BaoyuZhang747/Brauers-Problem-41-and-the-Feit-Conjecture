import Feit.B3LinearOriginalSixFamilyR48
import Feit.B3LinearOriginalFullStabilizersR47

/-! The actual six original range characters have the full inner-field
stabilizer. On each SAME selected shape the source supplies literal field
and diagonal normalizers and their action on T1,T2,J; the native paired
calculation derives field fixation, diagonal exchange and full stabilizers.
No character invariance, exchange or stabilizer equality is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSixStabilizersR48
open Representation B3LinearOriginalShapeSourceR48 B3LinearOriginalSixFamilyR48
open B3LinearOriginalGlobalSignRangesR48 HeckeBlockCorrectionR14 CyclicAutomorphismAmbient

section Actor
variable {G V A n Tab : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Ring A] [Algebra ℂ A] [Fintype n] [DecidableEq n]
  {rho : Representation ℂ G V} {shape : Fin 3} {q : ℂ}
  (S : RawShape (A:=A) (n:=n) (Tab:=Tab) rho shape q) (phi deltaG : MulAut G)

structure ActorSource where
  Phi : (Module.End ℂ V)ˣ
  PhiA : Commute Phi (actingUnit rho S.alpha.toAlgHom S.a)
  PhiB : Commute Phi (actingUnit rho S.alpha.toAlgHom S.b)
  PhiJ : Commute Phi (actingUnit rho S.alpha.toAlgHom S.j)
  PhiCov : ∀ g, Phi.val*rho g*Phi.inv=rho (phi g)
  delta : A ≃ₐ[ℂ] A
  D : (Module.End ℂ V)ˣ
  DeltaCov : ∀ g, D.val*rho g*D.inv=rho (deltaG g)
  DeltaConj : ∀ x : A, D.val*(S.alpha x).toLinearMap*D.inv=(S.alpha (delta x)).toLinearMap
  da : delta (S.a : A)=(S.a : A)
  db : delta (S.b : A)=(S.b : A)
  dj : delta (S.j : A)=-(S.j : A)
end Actor

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (rho : Representation ℂ G V)
  (p : Fin 3 → IntertwiningMap rho rho) (hp : ∀ k, IsIdempotentElem (p k))
  (A n Tab : Fin 3 → Type*) [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)]
  [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
  (q : ℝ) (S : ∀ k, RawShape (A:=A k) (n:=n k) (Tab:=Tab k)
    (p k).range.toRepresentation k (q : ℂ))
  (phi deltaG : MulAut G)
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi deltaG)
  (T : ∀ k, ActorSource (S k) phi deltaG)

include hform T in
theorem original_six_full_stabilizers (k : Fin 3) :
    (∀ g, character rho p hp A n Tab q S (k,true) (phi g)=character rho p hp A n Tab q S (k,true) g) ∧
    (∀ g, character rho p hp A n Tab q S (k,false) (phi g)=character rho p hp A n Tab q S (k,false) g) ∧
    (∀ g, character rho p hp A n Tab q S (k,false) (deltaG g)=character rho p hp A n Tab q S (k,true) g) ∧
    characterStabilizer (character rho p hp A n Tab q S (k,true))=(CyclicLiftSourceTransportR14.action phi).range ∧
    characterStabilizer (character rho p hp A n Tab q S (k,false))=(CyclicLiftSourceTransportR14.action phi).range := by
  let s := S k
  let t := T k
  obtain ⟨chip,chim,hpchar,hmchar,_,hfixp,hfixm,hswap,hstabp,hstabm⟩ :=
    B3LinearOriginalFullStabilizersR47.original_pair_full_stabilizers
      (p k).range.toRepresentation s.alpha s.eta s.i s.a s.b s.j s.braid s.ja s.jb
      s.words s.D s.longest s.span s.independent k (q : ℂ) s.q_nonzero
      s.basis s.labels s.murphy s.J_square s.t s.t_nonzero s.t_square
      t.Phi phi t.PhiA t.PhiB t.PhiJ t.PhiCov t.delta deltaG t.D
      t.DeltaCov t.DeltaConj t.da t.db t.dj hform
  have hpEq : character rho p hp A n Tab q S (k,true)=chip := by
    apply Subtype.ext
    exact (originalRange_character rho (p k) (hp k) ((S k).localProjector true)).symm.trans hpchar.symm
  have hmEq : character rho p hp A n Tab q S (k,false)=chim := by
    apply Subtype.ext
    exact (originalRange_character rho (p k) (hp k) ((S k).localProjector false)).symm.trans hmchar.symm
  rw [hpEq,hmEq]
  exact ⟨hfixp,hfixm,hswap,hstabp,hstabm⟩

end Feit.B3LinearOriginalSixStabilizersR48
