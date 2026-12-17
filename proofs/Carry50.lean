import Borrow50
namespace Stage50.Sum
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine Stage49.Lock
open Stage48.Watchdog (patch patchState patchOutcome)
open Stage50.Fix
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {w r pc j i a b g k t : Nat} {P : List Instr} {ρ m u : Mem w} {s : Config w}

theorem rem (h : Traced P ρ s t ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .rem i a b) (ok : bad i = false)
    (ha : a ≠ 8) (hb : b ≠ 8) :
    Traced P ρ s (t+1) ⟨pc+1,r,wr m i (m a % m b)⟩ := by
  have hi : i ≠ 8 := by intro he; subst i; contradiction
  apply h.join
  apply traced
  · rw [tick,e]; rfl
  · rw [e]; simp [allowed,blocked,addrOK,ok]
  · intro B; rw [e]; rfl
  · intro B
    have hu : patch m B a = m a := by simp [patch,ha]
    have hv : patch m B b = m b := by simp [patch,hb]
    rw [tick,e]
    simp only [hu,hv,patchState,← move _ _ _ _ hi]
    rfl

theorem store (h : Traced P ρ s t ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .store a b) (ha : a ≠ 8) (hb : b ≠ 8)
    (safe : (m 127).toNat ≤ (m a).toNat) (H : 128 ≤ (m a).toNat) :
    Traced P ρ s (t+1) ⟨pc+1,r,wr m (m a).toNat (m b)⟩ := by
  apply h.join
  apply traced
  · rw [tick,e]; rfl
  · rw [e]; simp [allowed,blocked,addrOK,safe]
  · intro B; rw [e]; simp [allowed,addrOK,patch,ha]
  · intro B
    have hu : patch m B a = m a := by simp [patch,ha]
    have hv : patch m B b = m b := by simp [patch,hb]
    rw [tick,e]
    simp only [hu,hv,patchState,← move _ _ _ _ (by omega : (m a).toNat ≠ 8)]
    rfl

def code (k : Nat) : List Instr :=
  [.load 78 71,.load 79 72,.load 80 73,.add 81 78 79,.add 81 81 77,
   .rem 82 81 80,.div 77 81 80,.store 74 82,
   .add 71 71 76,.add 72 72 76,.add 73 73 76,.add 74 74 76,.blt 74 75 k]

def gather (m : Mem w) : Mem w :=
  wr (wr (wr m 78 (m (m 71).toNat)) 79 (m (m 72).toNat)) 80 (m (m 73).toNat)

def compute (m : Mem w) : Mem w :=
  let xy := m 78+m 79
  let sum := xy+m 77
  wr (wr (wr (wr m 81 xy) 81 sum) 82 (sum % m 80)) 77 (sum / m 80)

def bump (m : Mem w) : Mem w :=
  wr (wr (wr (wr m 71 (m 71+m 76)) 72 (m 72+m 76)) 73 (m 73+m 76)) 74 (m 74+m 76)

def effect (m : Mem w) : Mem w :=
  let v := compute (gather m)
  bump (wr v (m 74).toNat (v 82))

theorem gathered (pos : Placed P k (code k)) (ρ : Mem w) (r : Nat)
    (hi : 128 ≤ (m 71).toNat) (hj : 128 ≤ (m 72).toNat) (hg : 128 ≤ (m 73).toNat) :
    Traced P ρ ⟨k,r,m⟩ 3 ⟨k+3,r,gather m⟩ := by
  have g (a : Nat) (ha : a<13) := pos a ha
  have d := beginTrace P ρ k r m
  have d₁ := load d (i:=78) (a:=71) (g 0 (by decide)) rfl (by decide) (by omega)
  let v := wr m 78 (m (m 71).toNat)
  have d₂ : Traced P ρ ⟨k,r,m⟩ 2 ⟨k+2,r,wr v 79 (v (m 72).toNat)⟩ :=
    load d₁ (i:=79) (a:=72) (g 1 (by decide)) rfl (by decide) (show (m 72).toNat ≠ 8 by omega)
  have eqv : v (m 72).toNat = m (m 72).toNat := by simp [v,wr,show (m 72).toNat≠78 by omega]
  rw [eqv] at d₂
  let z := wr v 79 (m (m 72).toNat)
  have d₃ : Traced P ρ ⟨k,r,m⟩ 3 ⟨k+3,r,wr z 80 (z (m 73).toNat)⟩ :=
    load d₂ (i:=80) (a:=73) (g 2 (by decide)) rfl (by decide) (show (m 73).toNat ≠ 8 by omega)
  have eqz : z (m 73).toNat = m (m 73).toNat := by
    simp [z,v,wr,show (m 73).toNat≠79 by omega,show (m 73).toNat≠78 by omega]
  rw [eqz] at d₃
  exact d₃

theorem arithmetic (pos : Placed P k (code k)) (ρ m : Mem w) (r : Nat) :
    Traced P ρ ⟨k+3,r,m⟩ 4 ⟨k+7,r,compute m⟩ := by
  have g (a : Nat) (ha : a<13) := pos a ha
  have d := beginTrace P ρ (k+3) r m
  have d₁ := add d (i:=81) (a:=78) (b:=79) (g 3 (by decide)) rfl (by decide) (by decide)
  have d₂ := add d₁ (i:=81) (a:=81) (b:=77) (g 4 (by decide)) rfl (by decide) (by decide)
  have d₃ := rem d₂ (i:=82) (a:=81) (b:=80) (g 5 (by decide)) rfl (by decide) (by decide)
  exact Stage49.ProbeRAM.quotient d₃ (i:=77) (a:=81) (b:=80) (g 6 (by decide))
    rfl (by decide) (by decide)

theorem advanced (pos : Placed P k (code k)) (ρ m : Mem w) (r : Nat) :
    Traced P ρ ⟨k+8,r,m⟩ 5 ⟨if bump m 74 < bump m 75 then k else k+13,r,bump m⟩ := by
  have g (a : Nat) (ha : a<13) := pos a ha
  have d := beginTrace P ρ (k+8) r m
  have d₁ := add d (i:=71) (a:=71) (b:=76) (g 8 (by decide)) rfl (by decide) (by decide)
  have d₂ := add d₁ (i:=72) (a:=72) (b:=76) (g 9 (by decide)) rfl (by decide) (by decide)
  have d₃ := add d₂ (i:=73) (a:=73) (b:=76) (g 10 (by decide)) rfl (by decide) (by decide)
  have d₄ := add d₃ (i:=74) (a:=74) (b:=76) (g 11 (by decide)) rfl (by decide) (by decide)
  exact branch d₄ (i:=k) (a:=74) (b:=75) (g 12 (by decide)) (by decide) (by decide)

theorem single (pos : Placed P k (code k)) (ρ : Mem w) (r : Nat)
    (hi : 128 ≤ (m 71).toNat) (hj : 128 ≤ (m 72).toNat) (hg : 128 ≤ (m 73).toNat)
    (ha : 128 ≤ (m 74).toNat) (hS : (m 127).toNat ≤ (m 74).toNat) :
    Traced P ρ ⟨k,r,m⟩ 13 ⟨if effect m 74 < effect m 75 then k else k+13,r,effect m⟩ := by
  have h := (gathered pos ρ r hi hj hg).join (arithmetic pos ρ _ r)
  have h' := store h (a:=74) (b:=82) (pos 7 (by simp [code])) (by decide) (by decide) hS ha
  exact h'.join (advanced pos ρ _ r)

#print axioms single
end Stage50.Sum
