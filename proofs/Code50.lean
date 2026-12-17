import Packed50
import Exact50
namespace Stage50.Dictionary
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage48.Watchdog (patch patchState)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {w n : Nat} {m : Mem w}

def encoder : List Instr :=
  [.mul 70 86 85,.add 70 70 87,.mul 70 70 85,
   .add 70 70 88,.mul 70 70 85,.add 70 70 89]

theorem scalar (m : Mem w) (hw : 4*n ≤ w) (h : (m 85).toNat = 2^n)
    (hx : ∀ i, 86 ≤ i → i ≤ 89 → (m i).toNat < 2^n) :
    (((((m 86*m 85 + m 87)*m 85 + m 88)*m 85 + m 89))).toNat =
      Index.pack (2^n) (m 86).toNat (m 87).toNat (m 88).toNat (m 89).toNat := by
  let k := Index.pack (2^n) (m 86).toNat (m 87).toNat (m 88).toNat (m 89).toNat
  have hk : k < 2^w := by
    apply Nat.lt_of_lt_of_le (Index.bound (hx _ (by decide) (by decide)) (hx _ (by decide) (by decide))
      (hx _ (by decide) (by decide)) (hx _ (by decide) (by decide)))
    rw [← Nat.pow_mul,Nat.mul_comm n]
    exact Nat.pow_le_pow_right (by decide) hw
  have e : BitVec.ofNat w k = ((m 86*m 85 + m 87)*m 85 + m 88)*m 85 + m 89 := by
    simp [k,Index.pack,←h,BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [←e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hk]

theorem encode (pre tail : List Instr) (ρ : Mem w) (r : Nat)
    (hw : 4*n ≤ w) (h : (m 85).toNat = 2^n)
    (hx : ∀ i, 86 ≤ i → i ≤ 89 → (m i).toNat < 2^n) :
    ∃ u, Traced (pre ++ (encoder ++ tail)) ρ ⟨pre.length,r,m⟩ 6 ⟨pre.length+6,r,u⟩ ∧
      (u 70).toNat = Index.pack (2^n) (m 86).toNat (m 87).toNat (m 88).toNat (m 89).toNat ∧
      ∀ i, i ≠ 70 → u i = m i := by
  let P := pre ++ (encoder ++ tail)
  have g (i : Nat) (hi : i < 6) : P.getD (pre.length+i) .reject = encoder.getD i .reject := by
    simp only [P,List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (show i < encoder.length from hi)]
  have t := beginTrace P ρ pre.length r m
  have a := mul (i:=70) (a:=86) (b:=85) t (g 0 (by decide)) rfl (by decide) (by decide)
  have b := add (i:=70) (a:=70) (b:=87) a (g 1 (by decide)) rfl (by decide) (by decide)
  have c := mul (i:=70) (a:=70) (b:=85) b (g 2 (by decide)) rfl (by decide) (by decide)
  have d := add (i:=70) (a:=70) (b:=88) c (g 3 (by decide)) rfl (by decide) (by decide)
  have e := mul (i:=70) (a:=70) (b:=85) d (g 4 (by decide)) rfl (by decide) (by decide)
  have f := add (i:=70) (a:=70) (b:=89) e (g 5 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,f,scalar m hw h hx,?_⟩
  intro i hi
  simp [wr,hi]

def init : List Instr :=
  [.one 82,.shl 85 82 126,.mul 72 85 85,.mul 72 72 72,.add 73 72 72]

theorem setup (pre tail : List Instr) (ρ : Mem w) (r : Nat)
    (hw : 4*n+2 ≤ w) (h : (m 126).toNat = n) :
    ∃ u, Traced (pre ++ (init ++ tail)) ρ ⟨pre.length,r,m⟩ 5 ⟨pre.length+5,r,u⟩ ∧
      (u 85).toNat = 2^n ∧ (u 72).toNat = bank n ∧ (u 73).toNat = 2*bank n ∧
      ∀ i, i ≠ 72 → i ≠ 73 → i ≠ 82 → i ≠ 85 → u i = m i := by
  let P := pre ++ (init ++ tail)
  have g (i : Nat) (hi : i < 5) : P.getD (pre.length+i) .reject = init.getD i .reject := by
    simp only [P,List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (show i < init.length from hi)]
  have a := one (i:=82) (beginTrace P ρ pre.length r m) (g 0 (by decide)) rfl
  let v := wr m 82 1
  let R := (1:BitVec w) <<< m 126
  have eg : P.getD (pre.length+1) .reject = .shl 85 82 126 := g 1 (by decide)
  have b : Traced P ρ ⟨pre.length,r,m⟩ 2 ⟨pre.length+2,r,wr v 85 R⟩ := by
    apply a.join (k:=1)
    apply traced
    · rw [tick,eg]; rfl
    · rw [eg]; rfl
    · intro B; rw [eg]; rfl
    · intro B; rw [tick,eg]
      simp only [patchState,← move _ _ _ _ (by decide : 85 ≠ 8)]
      rfl
  have c := mul (i:=72) (a:=85) (b:=85) b (g 2 (by decide)) rfl (by decide) (by decide)
  have d := mul (i:=72) (a:=72) (b:=72) c (g 3 (by decide)) rfl (by decide) (by decide)
  have e := add (i:=73) (a:=72) (b:=72) d (g 4 (by decide)) rfl (by decide) (by decide)
  have h1 : (1:BitVec w).toNat = 1 := BitVec.toNat_one (by omega)
  have hr : R.toNat = 2^n := by
    change ((1:BitVec w) <<< (m 126).toNat).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,h1,Nat.one_mul,h,Nat.mod_eq_of_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))]
  have hk : bank n * 4 ≤ 2^w := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) hw
    rw [Nat.pow_add] at hh
    exact hh
  have hj : 0 < bank n := Nat.pow_pos (by decide)
  have h2 : (R*R).toNat = 2^(n+n) := by
    rw [BitVec.toNat_mul,hr,← Nat.pow_add,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  have h4 : (R*R*(R*R)).toNat = bank n := by
    rw [BitVec.toNat_mul,h2,← Nat.pow_add,show n+n+(n+n) = 4*n by omega]
    exact Nat.mod_eq_of_lt (show bank n < 2^w by omega)
  refine ⟨_,e,hr,h4,?_,?_⟩
  · change (R*R*(R*R)+R*R*(R*R)).toNat = _
    rw [BitVec.toNat_add,h4,Nat.mod_eq_of_lt (by omega)]
    omega
  · intro i hi hj hk hl
    simp [v,wr,hi,hj,hk,hl]

#print axioms scalar
#print axioms encode
#print axioms setup
end Stage50.Dictionary
