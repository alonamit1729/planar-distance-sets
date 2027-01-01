-- Prints, with every implicit argument, instance and universe, the 15 definitions that the statements
-- (P2) and (P3) use, as `Statement.lean` of this folder has them (Lean 4.35.0). Run from the folder
-- with LEAN_PATH as in ../check.sh, after it.
import PriceBridge.Statement
set_option pp.all true
set_option pp.proofs true
set_option pp.mvars true
set_option pp.fieldNotation false
#print ArithmeticRigidity.distSet
#print ArithmeticRigidity.D
#print ArithmeticRigidity.FewDistances
#print ArithmeticRigidity.Lof
#print ArithmeticRigidity.Wof
#print ArithmeticRigidity.ConjStable
#check @ArithmeticRigidity.numberFieldOfFinite
#print ArithmeticRigidity.IsRadii
#print ArithmeticRigidity.IsBoxData
#print ArithmeticRigidity.AdmitsBoxWithField
#print ArithmeticRigidity.AdmitsBox
#print ArithmeticRigidity.AdmitsBoxDegLE
#print ArithmeticRigidity.LiesInFieldOfDegLE
#print ArithmeticRigidity.PriceP2
#print ArithmeticRigidity.PriceP3
