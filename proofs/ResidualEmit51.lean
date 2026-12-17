import AliasVisit51

/-! Final residual emission at the existing Endgame boundary. Inputs in
    registers 16/17 point to disjoint canonical residue arrays of the
    *already rounded* checksum and alias totals, modulo 4Q, each in
    target-major (base re, base im, probe0 re, probe0 im, ...) order.
    Each number occupies nine words with radices Fix.digits n ++ [128].
    The writer uses no random words and preserves the factor and Seal
    subject to the stated disjointness/address conditions. The full trace,
    exact packet computation and score/character realization are open. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft

def residualDigit : List Instr := [.load 42 30,.load 43 31,.sub 44 38 82,.sub 44 44 43,.add 44 44 42,.add 44 44 39,.rem 45 44 38,.div 39 44 38,.store 32 45,.add 30 30 82,.add 31 31 82,.add 32 32 82]
def residualTop : List Instr := [.load 42 30,.load 43 31,.sub 44 36 82,.sub 44 44 43,.add 44 44 42,.add 44 44 39,.add 44 44 37,.rem 45 44 36,.store 32 45,.add 30 30 82,.add 31 31 82,.add 32 32 82]
def residualScalar : List Instr :=
  [.add 39 82 83,.add 38 34 83] ++ (residualDigit ++
  ([.add 38 35 83] ++ ((List.replicate 7 residualDigit).flatten ++ residualTop)))

def residualInit : List Instr := [.one 82,.sub 83 82 82,.sub 34 126 82,.shl 34 82 34,.add 35 82 82,.add 35 35 35,.add 35 126 35,.shl 35 82 35,.add 37 82 82,.add 37 37 37,.add 37 37 37,.add 37 37 37,.add 37 37 37,.add 37 37 37,.add 36 37 37,.add 29 82 82,.add 29 29 29,.add 29 29 29,.add 29 29 82,.add 29 29 29,.mul 18 126 7,.add 18 18 18,.add 18 18 127,.mul 19 126 7,.mul 19 19 29,.add 19 19 18,.add 21 83 83]

def residualEmitCode (p : Nat) : List Instr :=
  residualInit ++ ([.add 22 83 83,.add 25 16 29,.add 26 17 29] ++ ([.add 30 16 83,.add 31 17 83,.add 32 18 83] ++
  (residualScalar ++ (residualScalar ++ ([.add 18 32 83,.add 30 25 83,.add 31 26 83,.add 32 19 83] ++
  (residualScalar ++ (residualScalar ++ ([.add 25 30 83,.add 26 31 83,.add 19 32 83,.add 22 22 82] ++
  ([.blt 22 126 (p+30)] ++ ([.add 16 25 83,.add 17 26 83,.add 21 21 82] ++ [.blt 21 7 (p+27)]))))))))))

set_option maxRecDepth 16384

theorem residualScalar_length : residualScalar.length = 111 := rfl
theorem residualEmitCode_length (p : Nat) : (residualEmitCode p).length = 490 := by
  simp only [residualEmitCode,List.length_append,residualScalar_length]
  rfl

#print axioms residualScalar_length
#print axioms residualEmitCode_length
end Stage51.Composition
