import Feit.FiniteModelSteinbergGeneralR11

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.FiniteModelSteinbergGeneralR11.LangStatement
#check @Feit.FiniteModelSteinbergGeneralR11.FiniteFixedStatement

set_option pp.all false
set_option pp.explicit false
set_option pp.proofs false
#print Feit.FiniteModelSteinbergGeneralR11.LangStatement
#print Feit.FiniteModelSteinbergGeneralR11.FiniteFixedStatement
