import Solver
namespace Stage49.ProbeRAM
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine Stage49.Lock
open Stage48.Watchdog (patch patchState patchOutcome)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {w r pc a b i j : Nat} {P : List Instr} {ρ m : Mem w} {s : Config w}

def flag : List Instr :=
  [.one 42,.add 43 42 42,.mul 44 43 43,.mul 44 44 44,.sub 44 44 43,
   .div 45 40 44,.div 46 41 44,.add 27 45 46,.div 27 27 27]

theorem quotient (h : Traced P ρ s j ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .div i a b) (ok : bad i = false)
    (ha : a ≠ 8) (hb : b ≠ 8) :
    Traced P ρ s (j+1) ⟨pc+1,r,wr m i (m a / m b)⟩ := by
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

def fourteen (w : Nat) : BitVec w :=
  let two : BitVec w := 1+1
  let four := two*two
  four*four-two

theorem constant (h : 5 ≤ w) : (fourteen w).toNat = 14 := by
  have cap : 16 < 2^w := Nat.lt_of_lt_of_le (by decide : 16 < 2^5)
    (Nat.pow_le_pow_right (by decide) h)
  have ht : ((1:BitVec w)+1).toNat = 2 := by
    have one : (1:BitVec w).toNat = 1 := BitVec.toNat_one (by omega)
    rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega)]
  let f : BitVec w := (1+1)*(1+1)
  have hf : f.toNat = 4 := by
    rw [show f = (1+1)*(1+1) by rfl,BitVec.toNat_mul,ht,Nat.mod_eq_of_lt (by omega)]
  have hs : (f*f).toNat = 16 := by
    rw [BitVec.toNat_mul,hf,Nat.mod_eq_of_lt (by omega)]
  change (f*f-(1+1)).toNat = _
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),hs,ht]

theorem compare (pre tail : List Instr) (m ρ : Mem w) (r : Nat)
    (hw : 5 ≤ w) (hx : (m 40).toNat ≤ 15) (hy : (m 41).toNat ≤ 15) :
    ∃ u, Traced (pre ++ (flag ++ tail)) ρ ⟨pre.length,r,m⟩ 9 ⟨pre.length+9,r,u⟩ ∧
      (u 27).toNat = (if 14 ≤ (m 40).toNat ∨ 14 ≤ (m 41).toNat then 1 else 0) ∧
      ∀ k, k ≠ 27 → (k < 42 ∨ 46 < k) → u k = m k := by
  let L := pre ++ (flag ++ tail)
  have get (k : Nat) (h : k < 9) :
      L.getD (pre.length+k) .reject = flag.getD k .reject := by
    simp only [L,List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (show k < flag.length from h)]
  have t := beginTrace L ρ pre.length r m
  have t₁ := one (i:=42) t (get 0 (by decide)) rfl
  have t₂ := add (i:=43) (a:=42) (b:=42) t₁ (get 1 (by decide)) rfl (by decide) (by decide)
  have t₃ := mul (i:=44) (a:=43) (b:=43) t₂ (get 2 (by decide)) rfl (by decide) (by decide)
  have t₄ := mul (i:=44) (a:=44) (b:=44) t₃ (get 3 (by decide)) rfl (by decide) (by decide)
  have t₅ := sub (i:=44) (a:=44) (b:=43) t₄ (get 4 (by decide)) rfl (by decide) (by decide)
  have t₆ := quotient (i:=45) (a:=40) (b:=44) t₅ (get 5 (by decide)) rfl (by decide) (by decide)
  have t₇ := quotient (i:=46) (a:=41) (b:=44) t₆ (get 6 (by decide)) rfl (by decide) (by decide)
  have t₈ := add (i:=27) (a:=45) (b:=46) t₇ (get 7 (by decide)) rfl (by decide) (by decide)
  have t₉ := quotient (i:=27) (a:=27) (b:=27) t₈ (get 8 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t₉,?_,?_⟩
  · let z := m 40 / fourteen w + m 41 / fourteen w
    change (z/z).toNat = _
    have cap : 32 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    have hz : z.toNat = (m 40).toNat/14+(m 41).toNat/14 := by
      unfold z
      rw [BitVec.toNat_add,BitVec.toNat_udiv,BitVec.toNat_udiv,
        constant hw,Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_udiv]
    split
    · exact Nat.div_self (by omega)
    · rw [show z.toNat = 0 by omega]
  · intro k hk hr
    simp only [wr,ite_eq_right hk,ite_eq_right (by omega : k ≠ 42),
      ite_eq_right (by omega : k ≠ 43),ite_eq_right (by omega : k ≠ 44),
      ite_eq_right (by omega : k ≠ 45),ite_eq_right (by omega : k ≠ 46)]

#print axioms quotient
#print axioms constant
#print axioms compare
end Stage49.ProbeRAM
