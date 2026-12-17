import Borrow50
namespace Stage50.Emit
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine Stage49.Lock Stage50.Fix
open Stage48.Watchdog (patch patchState patchOutcome)
variable {w a k : Nat} {P : List Instr} {m : Mem w}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def initCode : List Instr := [.one 71, .sub 72 71 71, .add 73 50 72]

def report (k : Nat) : List Instr := [.store 73 69, .add 73 73 71, .blt 73 56 k]

theorem init_trace (ρ : Mem w) (r : Nat) (pos : Placed P k initCode) (hw : 5 ≤ w) :
    ∃ u, Traced P ρ ⟨k,r,m⟩ 3 ⟨k+3,r,u⟩ ∧
      (u 71).toNat = 1 ∧ u 73 = m 50 ∧ ∀ z, z < 71 ∨ 73 < z → u z = m z := by
  have t := beginTrace P ρ k r m
  have t₁ := one (i:=71) t (pos 0 (by decide)) rfl
  have t₂ := sub (i:=72) (a:=71) (b:=71) t₁ (pos 1 (by decide)) rfl (by decide) (by decide)
  have t₃ := add (i:=73) (a:=50) (b:=72) t₂ (pos 2 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t₃,?_,?_,?_⟩
  · exact BitVec.toNat_one (by omega)
  · change m 50 + (1-1) = _
    rw [BitVec.sub_self,BitVec.add_zero]
  · intro z hz
    simp only [wr,ite_eq_right (by omega : z ≠ 71),ite_eq_right (by omega : z ≠ 72),
      ite_eq_right (by omega : z ≠ 73)]

/-- Indirect stores must avoid the timer patch and pass the locked lower-bound check. -/
theorem store (ρ : Mem w) (r : Nat) (fetch : P.getD k .reject = .store 73 69)
    (hs : (m 127).toNat ≤ a) (ha : 128 ≤ a) (hp : (m 73).toNat = a) :
    Traced P ρ ⟨k,r,m⟩ 1 ⟨k+1,r,wr m a (m 69)⟩ := by
  subst a
  apply traced
  · rw [tick,fetch]; rfl
  · rw [fetch]
    simp [allowed,addrOK,blocked,hs]
  · intro B; rw [fetch]; rfl
  · intro B
    rw [tick,fetch]
    simp only [patchState,← move _ _ _ _ (show (m 73).toNat ≠ 8 by omega)]
    rfl

def loopPC (k len : Nat) := if len = 0 then k+42 else k

theorem report_trace (ρ : Mem w) (r len : Nat) (pos : Placed P (k+39) (report k))
    (hs : (m 127).toNat ≤ a) (ha : 128 ≤ a) (hp : (m 73).toNat = a)
    (ho : (m 71).toNat = 1) (he : (m 56).toNat = a+1+len) :
    ∃ u, Traced P ρ ⟨k+39,r,m⟩ 3 ⟨loopPC k len,r,u⟩ ∧ u a = m 69 ∧
      (u 73).toNat = a+1 ∧ ∀ z, z ≠ a → z ≠ 73 → u z = m z := by
  have g (i : Nat) (hi : i < 3) := pos i hi
  have t := store ρ r (g 0 (by decide)) hs ha hp
  have t₁ := add (i:=73) (a:=73) (b:=71) t (g 1 (by decide)) rfl (by decide) (by decide)
  have t₂ := branch (a:=73) (b:=56) (i:=k) t₁ (g 2 (by decide)) (by decide) (by decide)
  let v := wr m a (m 69)
  let u := wr v 73 (v 73 + v 71)
  have h : (u 73).toNat = a+1 := by
    change (v 73 + v 71).toNat = _
    simp only [v,wr,ite_eq_right (show 73 ≠ a by omega),ite_eq_right (show 71 ≠ a by omega)]
    rw [BitVec.toNat_add,hp,ho,Nat.mod_eq_of_lt (by omega)]
  have f (z : Nat) (hz : z ≠ a) (hz' : z ≠ 73) : u z = m z := by
    simp only [u,v,wr,ite_eq_right hz,ite_eq_right hz']
  have e : (if u 73 < u 56 then k else k+42) = loopPC k len := by
    simp only [BitVec.lt_def, h, f 56 (by omega) (by decide), he, loopPC]
    split <;> split <;> omega
  change Traced P ρ _ 3 ⟨if u 73 < u 56 then k else k+42,r,u⟩ at t₂
  rw [e] at t₂
  refine ⟨u,t₂,?_,h,f⟩
  simp [u,v,wr,show a ≠ 73 by omega]

#print axioms init_trace
#print axioms store
#print axioms report_trace
end Stage50.Emit
