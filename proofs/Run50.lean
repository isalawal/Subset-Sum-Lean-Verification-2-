import Code50
namespace Stage50.Dictionary
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock Stage49.Bounds
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {w a n b B : Nat} {m : Mem w} {xs : List Nat}

def program (pc : Nat) := init ++ pass (pc+5)

/-- The entire fixed 28-instruction scan after any prefix, before any suffix. -/
theorem program_exec (pre tail : List Instr) (ρ : Mem w) (r : Nat)
    (hw : 4*n+2 ≤ w) (h : (m 126).toNat = n)
    (hg : (m 127).toNat ≤ bank n)
    (hr : Read m a (bank n) (bank n) xs) :
    ∃ t ≤ 18*xs.length+10, ∃ z out,
      Traced (pre ++ (program pre.length ++ tail)) ρ ⟨pre.length,r,m⟩ t
        ⟨pre.length+28,r,z⟩ ∧
      Dict z (bank n) (2*bank n) (bank n) out ∧
      (∀ i, (i < 70 ∨ 85 < i) → (i < bank n ∨ 3*bank n ≤ i) → z i = m i) ∧
      out.Nodup ∧ ∀ v, v ∈ out ↔ v ∈ xs := by
  obtain ⟨u,ti,_,hd,hs,hu⟩ := setup pre (pass (pre.length+5) ++ tail) ρ r hw h
  have hc : Code (pre ++ (init ++ (pass (pre.length+5) ++ tail))) (pre.length+5) := by
    have h := linked (pre ++ init) tail
    rw [List.length_append,show init.length = 5 by rfl,List.append_assoc] at h
    exact h
  have hz := hr.hi
  have ha := hr.lo
  have hw' : 2*bank n+bank n < 2^w := by
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) hw
    rw [Nat.pow_add] at hpow
    change bank n * 4 ≤ 2^w at hpow
    omega
  have hr' : Read u a (bank n) (bank n) xs := by
    refine ⟨ha,hz,?_,?_,?_,hr.small⟩
    · rw [hu _ (by omega) (by omega) (by omega) (by omega),hr.start]
    · rw [hu _ (by omega) (by omega) (by omega) (by omega),hr.finish]
    · intro i v hv
      rw [hu _ (by omega) (by omega) (by omega) (by omega)]
      exact hr.mem _ _ hv
  have hg' : (u 127).toNat ≤ bank n := by
    rw [hu _ (by omega) (by omega) (by omega) (by omega)]
    exact hg
  obtain ⟨t,ht,z,out,tz,dz,fz,no,mem⟩ := compact hc hr' hg' hd hs hw' (by omega) ρ r
  rw [program,List.append_assoc]
  refine ⟨5+t,by omega,z,out,ti.join tz,dz,?_,no,mem⟩
  intro i hi hz
  rw [fz _ (by omega) (by omega), hu _ (by omega) (by omega) (by omega) (by omega)]

theorem strict_scan {x : Instance n} {m : Memory x} (pre tail : List Instr)
    (ρ : Memory x) (r : Nat) (hg : guarded n x.bits)
    (hs : Seal x m B) (hc : xs.length ≤ ticks n / 32)
    (hr : Read m a (bank n) (bank n) xs) :
    ∃ t < ticks n, ∃ z out,
      Traced (pre ++ (program pre.length ++ tail)) ρ ⟨pre.length,r,m⟩ t
        ⟨pre.length+28,r,z⟩ ∧
      Dict z (bank n) (2*bank n) (bank n) out ∧
      (∀ i, (i < 70 ∨ 85 < i) → (i < bank n ∨ 3*bank n ≤ i) → z i = m i) ∧
      out.Nodup ∧ ∀ v, v ∈ out ↔ v ∈ xs := by
  have hn := hg.1
  have hb : 1 ≤ x.bits := by unfold Instance.bits; omega
  have hd := (layout n x.bits (by omega) hb).1
  unfold firstFree at hd
  have hw : 4*n+2 ≤ wordLength n x.bits := by unfold wordLength; omega
  have hf := hs.boundary
  obtain ⟨t,ht,h⟩ := program_exec pre tail ρ r hw hs.len (by omega) hr
  have htick : 32 ≤ ticks n :=
    Nat.pow_le_pow_right (by decide : 0<2) (show 5 ≤ 1213*n/2490 by omega)
  exact ⟨t,by omega,h⟩

#print axioms program_exec
#print axioms strict_scan
end Stage50.Dictionary
