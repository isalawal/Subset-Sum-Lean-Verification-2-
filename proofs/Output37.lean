import Hints37
import Compute
namespace Stage47.N37
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000
def kb := Box.mk 5950792530000000000000000000000000000000 5950792550000000000000000000000000000000 true
theorem normCheck : fits (normBox 37 rz sz 0) kb = true := by decide +kernel
def output := elem ct c0 h0 0 kb
def m1 := scaleDown (total (fun i => (output i).1) 37) 37
def m2 := scaleDown (total (fun i => (output i).2) 37) 37
def cutC := ex (mul lambdab ρcb)
def cutF := ex (mul lambdab ρfb)
theorem compare : below m1 cutC = true ∧ below m2 cutF = true ∧ 0 < m1.lo ∧ 0 < m2.lo ∧ below cutC m2 = true := by decide +kernel
#print axioms compare
#print axioms normCheck
end Stage47.N37
