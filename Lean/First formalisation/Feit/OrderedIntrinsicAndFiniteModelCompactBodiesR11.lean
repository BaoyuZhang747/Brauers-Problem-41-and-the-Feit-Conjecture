import Feit.TypeAOrderedIntrinsicToralInputR11
import Feit.FiniteModelSteinbergR11

/-! Read-only compact printing of six already-passed definitions.
Normal notation and implicit-argument presentation are restored; full types,
explicit body output and exact selected sources remain independent evidence.
This module constructs no witness or proof and changes no source definition. -/
set_option pp.all false
set_option pp.explicit false
set_option pp.proofs false
set_option pp.universes true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.width 120

#print Feit.TypeAOrderedIntrinsicToralInputR11.ToralColumn
#print Feit.TypeAOrderedIntrinsicToralInputR11.CanonicalExistenceStatement
#print Feit.TypeAOrderedIntrinsicToralInputR11.TaylorColumnProjectionStatement
#print Feit.FiniteModelSteinbergR11.Domain
#print Feit.FiniteModelSteinbergR11.LangStatement
#print Feit.FiniteModelSteinbergR11.FiniteFixedStatement
