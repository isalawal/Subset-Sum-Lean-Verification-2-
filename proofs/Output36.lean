import Hints36
import Compute
namespace Stage47.N36
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000
def kb := Box.mk 5950796060000000000000000000000000000000 5950796080000000000000000000000000000000 true
theorem normCheck : fits (normBox 36 rz sz 0) kb = true := by decide +kernel
def output := elem ct c0 h0 0 kb
def m1 := scaleDown (total (fun i => (output i).1) 36) 36
def m2 := scaleDown (total (fun i => (output i).2) 36) 36
def cutC := ex (mul lambdab ρcb)
def cutF := ex (mul lambdab ρfb)
theorem compare : below m1 cutC = true ∧ below m2 cutC = true ∧ 0 < m1.lo ∧ 0 < m2.lo := by decide +kernel
#print axioms compare
#print axioms normCheck
end Stage47.N36
