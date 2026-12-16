import Hints35
import Compute
namespace Stage47.N35
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000
def kb := Box.mk 5950766120000000000000000000000000000000 5950766140000000000000000000000000000000 true
theorem normCheck : fits (normBox 35 rz sz 0) kb = true := by decide +kernel
def output := elem ct c0 h0 0 kb
def m1 := scaleDown (total (fun i => (output i).1) 35) 35
def m2 := scaleDown (total (fun i => (output i).2) 35) 35
def cutC := ex (mul lambdab ρcb)
def cutF := ex (mul lambdab ρfb)
theorem compare : below cutF m1 = true ∧ below cutF m2 = true := by decide +kernel
#print axioms compare
#print axioms normCheck
end Stage47.N35
