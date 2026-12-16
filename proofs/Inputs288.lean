import Hints288
import Inputs
namespace Stage47.N288
set_option maxRecDepth 65536
set_option maxHeartbeats 400000000
theorem Inputs0 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 0 12 = true := by decide +kernel
theorem Inputs12 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 12 12 = true := by decide +kernel
theorem Inputs24 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 24 12 = true := by decide +kernel
theorem Inputs36 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 36 12 = true := by decide +kernel
theorem Inputs48 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 48 12 = true := by decide +kernel
theorem Inputs60 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 60 12 = true := by decide +kernel
theorem Inputs72 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 72 12 = true := by decide +kernel
theorem Inputs84 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 84 12 = true := by decide +kernel
theorem Inputs96 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 96 12 = true := by decide +kernel
theorem Inputs108 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 108 12 = true := by decide +kernel
theorem Inputs120 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 120 12 = true := by decide +kernel
theorem Inputs132 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 132 12 = true := by decide +kernel
theorem Inputs144 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 144 12 = true := by decide +kernel
theorem Inputs156 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 156 12 = true := by decide +kernel
theorem Inputs168 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 168 12 = true := by decide +kernel
theorem Inputs180 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 180 12 = true := by decide +kernel
theorem Inputs192 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 192 12 = true := by decide +kernel
theorem Inputs204 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 204 12 = true := by decide +kernel
theorem Inputs216 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 216 12 = true := by decide +kernel
theorem Inputs228 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 228 12 = true := by decide +kernel
theorem Inputs240 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 240 12 = true := by decide +kernel
theorem Inputs252 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 252 12 = true := by decide +kernel
theorem Inputs264 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 264 12 = true := by decide +kernel
theorem Inputs276 : allB (inputCheck sCoeffs 288 ct st sf sw sz) 276 12 = true := by decide +kernel
theorem InputsAll : AtAll 288 (inputCheck sCoeffs 288 ct st sf sw sz) := by
  intro i hi
  by_cases h0 : i < 12
  · exact allB_ok Inputs0 i (by omega) (by omega)
  by_cases h12 : i < 24
  · exact allB_ok Inputs12 i (by omega) (by omega)
  by_cases h24 : i < 36
  · exact allB_ok Inputs24 i (by omega) (by omega)
  by_cases h36 : i < 48
  · exact allB_ok Inputs36 i (by omega) (by omega)
  by_cases h48 : i < 60
  · exact allB_ok Inputs48 i (by omega) (by omega)
  by_cases h60 : i < 72
  · exact allB_ok Inputs60 i (by omega) (by omega)
  by_cases h72 : i < 84
  · exact allB_ok Inputs72 i (by omega) (by omega)
  by_cases h84 : i < 96
  · exact allB_ok Inputs84 i (by omega) (by omega)
  by_cases h96 : i < 108
  · exact allB_ok Inputs96 i (by omega) (by omega)
  by_cases h108 : i < 120
  · exact allB_ok Inputs108 i (by omega) (by omega)
  by_cases h120 : i < 132
  · exact allB_ok Inputs120 i (by omega) (by omega)
  by_cases h132 : i < 144
  · exact allB_ok Inputs132 i (by omega) (by omega)
  by_cases h144 : i < 156
  · exact allB_ok Inputs144 i (by omega) (by omega)
  by_cases h156 : i < 168
  · exact allB_ok Inputs156 i (by omega) (by omega)
  by_cases h168 : i < 180
  · exact allB_ok Inputs168 i (by omega) (by omega)
  by_cases h180 : i < 192
  · exact allB_ok Inputs180 i (by omega) (by omega)
  by_cases h192 : i < 204
  · exact allB_ok Inputs192 i (by omega) (by omega)
  by_cases h204 : i < 216
  · exact allB_ok Inputs204 i (by omega) (by omega)
  by_cases h216 : i < 228
  · exact allB_ok Inputs216 i (by omega) (by omega)
  by_cases h228 : i < 240
  · exact allB_ok Inputs228 i (by omega) (by omega)
  by_cases h240 : i < 252
  · exact allB_ok Inputs240 i (by omega) (by omega)
  by_cases h252 : i < 264
  · exact allB_ok Inputs252 i (by omega) (by omega)
  by_cases h264 : i < 276
  · exact allB_ok Inputs264 i (by omega) (by omega)
  by_cases h276 : i < 288
  · exact allB_ok Inputs276 i (by omega) (by omega)
  omega
#print axioms InputsAll
end Stage47.N288
