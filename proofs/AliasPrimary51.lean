import PrimeTrace51
import DirectBuild51

/-! Actual primary and shared-phase prefix of the frozen alias continuation.
    The existing prime sampler is embedded without changing any instruction.
    One accepted primary prime is followed by exactly n modulo-P phase
    words. These phases are retained for all translated probes. No new
    prime or phase draw is performed by this prefix after that point. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Dictionary (store)
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}

def primarySetup51 : List Instr := [
  .one 82, .sub 83 82 82, .one 45,
  .add 45 45 45, .add 45 45 82, .add 45 45 45,
  .add 45 45 82, .add 45 45 45, .add 45 45 82,
  .add 45 45 45, .add 45 45 82, .add 45 45 45,
  .add 45 45 45, .add 45 45 82, .add 45 45 45,
  .add 45 45 82, .add 45 45 45, .add 45 45 82,
  .add 45 45 45, .add 45 45 82, .add 45 45 45,
  .add 45 45 45, .add 45 45 82, .add 45 45 45,
  .add 45 45 45, .add 45 45 82, .add 45 45 45,
  .add 45 45 82, .add 45 45 45, .add 45 45 45,
  .add 45 45 82, .add 45 45 45, .add 45 45 82,
  .add 45 45 45, .one 46, .add 46 46 46,
  .add 46 46 82, .add 46 46 46, .add 46 46 82,
  .add 46 46 46, .add 46 46 82, .add 46 46 46,
  .add 46 46 46, .add 46 46 82, .add 46 46 46,
  .add 46 46 46, .add 46 46 46, .add 46 46 46,
  .add 46 46 46, .add 46 46 82, .add 46 46 46,
  .add 46 46 46, .add 46 46 46, .add 46 46 82,
  .add 46 46 46, .add 46 46 46, .add 46 46 46,
  .add 46 46 46, .add 46 46 46, .add 46 46 46,
  .mul 45 45 126, .div 45 45 46, .shl 0 82 45,
  .mul 46 126 126, .add 47 82 82, .add 47 47 82,
  .div 46 46 47, .add 48 45 82, .mul 1 48 46,
  .add 1 1 1, .sub 2 82 82, .add 3 82 83
  ]

def phaseSetup51 : List Instr := [
  .add 40 4 83, .mul 41 63 63, .add 41 41 101,
  .add 42 41 126, .add 43 41 83
  ]

def phaseFill51 (p : Nat) : List Instr :=
  [.rand 44,.rem 44 44 40,.store 43 44,.add 43 43 82,.blt 43 42 p]

def aliasPrimaryCode (p : Nat) : List Instr :=
  primarySetup51 ++ (Stage49.Randomness.primeCode (p+72) ++
    (phaseSetup51 ++ phaseFill51 (p+92)))

theorem primarySetup51_length : primarySetup51.length = 72 := rfl
theorem aliasPrimaryCode_length (p : Nat) : (aliasPrimaryCode p).length = 97 := rfl

/-- The direct branch is complete source code. The randomized branch
    begins with the actual primary/phase prefix, then caller-supplied
    unfinished alias/packet/checksum instructions. Not a solver theorem. -/
def primaryRoutedMiddle (tail : List Instr) : List Instr :=
  directRoutedMiddle (aliasPrimaryCode (328+(directBuildCode 328).length) ++ tail)

def PhaseAt (P : List Instr) (p : Nat) : Prop :=
  ∀ i, i < 5 → P.getD (p+i) .reject = (phaseFill51 p).getD i .reject

def PhaseFrame (m u : Mem w) (F n : Nat) : Prop :=
  ∀ k, k ≠ 43 → k ≠ 44 → (k < F ∨ F+n ≤ k) → u k = m k

theorem PhaseFrame.trans {u v : Mem w} {F n : Nat}
    (a : PhaseFrame m u F n) (b : PhaseFrame u v F n) :
    PhaseFrame m v F n := fun i hi hj hk => (b i hi hj hk).trans (a i hi hj hk)

structure PhaseInv (ρ m : Mem w) (F n q r j : Nat) : Prop where
  safe : 128 ≤ F
  fence : (m 127).toNat ≤ F
  room : F+n < 2^w
  bound : j ≤ n
  ptr : (m 43).toNat = F+j
  finish : (m 42).toNat = F+n
  prime : (m 40).toNat = q
  one : (m 82).toNat = 1
  occupied : ∀ i, i < j → (m (F+i)).toNat = (ρ (r+i)).toNat % q

theorem phase_iter51 {F n q r j : Nat}
    (h : PhaseInv ρ m F n q r j) (hj : j < n)
    (e : PhaseAt P p) :
    ∃ u, Traced P ρ ⟨p,r+j,m⟩ 5
        ⟨if j+1<n then p else p+5,r+(j+1),u⟩ ∧
      PhaseInv ρ u F n q r (j+1) ∧ PhaseFrame m u F n := by
  have hs := h.safe
  have hf := h.fence
  have hr := h.room
  have t1 := Stage50.Opening.draw (ρ:=ρ) (m:=m) (r:=r+j) (e 0 (by decide)) (by decide)
  let v := wr m 44 (ρ (r+j))
  have t1' : Traced P ρ ⟨p,r+j,m⟩ 1 ⟨p+1,r+j+1,v⟩ := t1
  have t2 := prep_rem (i:=44) (a:=44) (b:=40) t1' (e 1 (by decide)) rfl (by decide) (by decide)
  let z := wr v 44 (ρ (r+j) % m 40)
  have t2' : Traced P ρ ⟨p,r+j,m⟩ 2 ⟨p+2,r+j+1,z⟩ := t2
  have ptr : (z 43).toNat = F+j := by simpa [z,v,wr] using h.ptr
  have fence : (z 127).toNat ≤ F := by simpa [z,v,wr] using hf
  have t3 := store (a:=43) (b:=44) t2' (e 2 (by decide)) (by decide) (by decide)
    (by rw [ptr]; omega) (by rw [ptr]; omega)
  let a := wr z (F+j) (ρ (r+j) % m 40)
  have t3' : Traced P ρ ⟨p,r+j,m⟩ 3 ⟨p+3,r+j+1,a⟩ := by
    simpa only [ptr,a,show z 44 = ρ (r+j) % m 40 by rfl] using t3
  have aptr : a 43 = m 43 := by simp [a,z,v,wr,show 43 ≠ F+j by omega]
  have aone : a 82 = m 82 := by simp [a,z,v,wr,show 82 ≠ F+j by omega]
  have t4 := add (i:=43) (a:=43) (b:=82) t3' (e 3 (by decide)) rfl (by decide) (by decide)
  let u := wr a 43 (m 43+m 82)
  have t4' : Traced P ρ ⟨p,r+j,m⟩ 4 ⟨p+4,r+j+1,u⟩ := by
    simpa only [aptr,aone,u] using t4
  have f (i : Nat) (h43 : i ≠ 43) (h44 : i ≠ 44) (hnew : i ≠ F+j) :
      u i = m i := by simp [u,a,z,v,wr,h43,h44,hnew]
  have up : (u 43).toNat = F+(j+1) := by
    simpa [u,wr,Nat.add_assoc] using alloc_add_exact h.ptr h.one (by omega)
  have ue : (u 42).toNat = F+n := by
    rw [f 42 (by decide) (by decide) (by omega)]; exact h.finish
  have t5 := branch (a:=43) (b:=42) (i:=p) t4' (e 4 (by decide)) (by decide) (by decide)
  have cond : u 43 < u 42 ↔ j+1<n := by rw [BitVec.lt_def,up,ue]; omega
  refine ⟨u,?_,⟨hs,?_,hr,by omega,up,ue,?_,?_,?_⟩,?_⟩
  · by_cases hlt : j+1<n
    · rw [ite_eq_left (cond.mpr hlt)] at t5
      rw [ite_eq_left hlt]
      simpa only [Nat.add_assoc] using t5
    · rw [ite_eq_right (mt cond.mp hlt)] at t5
      rw [ite_eq_right hlt]
      simpa only [Nat.add_assoc] using t5
  · rw [f 127 (by decide) (by decide) (by omega)]; exact hf
  · rw [f 40 (by decide) (by decide) (by omega)]; exact h.prime
  · rw [f 82 (by decide) (by decide) (by omega)]; exact h.one
  · intro i hi
    by_cases e : i=j
    · subst i
      have same : u (F+j) = ρ (r+j) % m 40 := by
        simp [u,a,wr,show F+j≠43 by omega]
      rw [same,BitVec.toNat_umod,h.prime]
    · rw [f _ (by omega) (by omega) (by omega)]
      exact h.occupied i (by omega)
  · intro k h43 h44 hk
    exact f k h43 h44 (by omega)

theorem phase_all51 {F n q r j : Nat} (h : PhaseInv ρ m F n q r j)
    (e : PhaseAt P p) :
    ∃ u, Traced P ρ ⟨if j<n then p else p+5,r+j,m⟩ (5*(n-j)) ⟨p+5,r+n,u⟩ ∧
      PhaseInv ρ u F n q r n ∧ PhaseFrame m u F n := by
  suffices main : ∀ k j (m : Mem w), n-j=k → PhaseInv ρ m F n q r j →
    ∃ u, Traced P ρ ⟨if j<n then p else p+5,r+j,m⟩ (5*k) ⟨p+5,r+n,u⟩ ∧
      PhaseInv ρ u F n q r n ∧ PhaseFrame m u F n from main (n-j) j m rfl h
  intro k
  induction k with
  | zero =>
    intro j m hk h
    have := h.bound
    have eq : j=n := by omega
    subst j
    simp only [Nat.lt_irrefl,↓reduceIte,Nat.mul_zero]
    exact ⟨m,beginTrace _ _ _ _ _,h,fun _ _ _ _ => rfl⟩
  | succ k ih =>
    intro j m hk h
    have hj : j<n := by omega
    obtain ⟨u,tu,hu,fu⟩ := phase_iter51 h hj e
    obtain ⟨v,tv,hv,fv⟩ := ih (j+1) u (by omega) hu
    rw [ite_eq_left hj]
    refine ⟨v,?_,hv,fu.trans fv⟩
    simpa only [Nat.mul_succ,Nat.add_comm (5*k) 5] using tu.join tv

#print axioms primarySetup51_length
#print axioms aliasPrimaryCode_length
#print axioms phase_iter51
#print axioms phase_all51

/-! Actual primary setup, on the original instruction list. The explicit
arithmetic pays for the 72 instructions and establishes the exact
PrimeState used by prime_success_trace. No extra tape words. -/
theorem primary_setup_trace51 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (hn : 1024≤n) (count : (m 126).toNat=n)
    (e : ∀ i, i<72 → P.getD (p+i) .reject=primarySetup51.getD i .reject) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 72 ⟨p+72,r,u⟩ ∧
      Stage49.Randomness.PrimeState u (Stage49.Randomness.primary n)
        (Stage49.Randomness.attempts n (Stage49.Randomness.primary n)) ∧
      (u 82).toNat=1 ∧ u 83=0 ∧
      (∀ i, (7≤i ∧ i<45) ∨ (48<i ∧ i<82) ∨ 83<i → u i=m i) := by
  let L := Stage49.Randomness.primary n
  have hw : 0<wordLength n b := by unfold wordLength; omega
  have scalar := (route_scalar_room (b:=b) hn).1
  have hL : L≤n := by unfold L Stage49.Randomness.primary; omega
  have hp : n+1≤2^n := Nat.lt_two_pow_self
  have pn : n≤2^n := by omega
  have quadBound : n^2≤2^n*2^n := by
    rw [Nat.pow_two n]
    exact Nat.mul_le_mul pn pn
  have bigRoom : 2*(n+1)*n^2<2^wordLength n b := by
    calc
      _ ≤ (2*2^n)*(2^n*2^n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) quadBound
      _ = 2^(1+n+n+n) := by simp only [Nat.pow_add,Nat.pow_one]; ac_rfl
      _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)
  have quadRoom : n^2<2^wordLength n b := by
    have h := Nat.mul_le_mul_right (n^2) (show 1≤2*(n+1) by omega)
    simp only [Nat.one_mul] at h
    omega
  have primeRoom : 2*2^L+2<2^wordLength n b := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) hL
    have pos : 0<2^n := Nat.pow_pos (by decide)
    calc
      _ ≤ 4*2^n := by omega
      _ = 2^(2+n) := by rw [Nat.pow_add]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)
  have halfBound : (L+1)*(n^2/3)≤(n+1)*n^2 :=
    Nat.mul_le_mul (by omega) (Nat.div_le_self _ _)
  have halfRoom : (L+1)*(n^2/3)<2^wordLength n b := by
    rw [Nat.mul_assoc] at bigRoom
    omega
  have twiceRoom : (L+1)*(n^2/3)+(L+1)*(n^2/3)<2^wordLength n b := by
    rw [Nat.mul_assoc] at bigRoom
    omega
  let v0 := (1 : BitVec (wordLength n b))
  have hv0 : v0.toNat = 1 := BitVec.toNat_one hw
  let v1 := (v0) - (v0)
  have hv1 : v1.toNat = 0 := route_sub_exact hv0 hv0 (by decide)
  let v2 := (1 : BitVec (wordLength n b))
  have hv2 : v2.toNat = 1 := BitVec.toNat_one hw
  let v3 := (v2) + (v2)
  have hv3 : v3.toNat = 2 := alloc_add_exact hv2 hv2 (by omega)
  let v4 := (v3) + (v0)
  have hv4 : v4.toNat = 3 := alloc_add_exact hv3 hv0 (by omega)
  let v5 := (v4) + (v4)
  have hv5 : v5.toNat = 6 := alloc_add_exact hv4 hv4 (by omega)
  let v6 := (v5) + (v0)
  have hv6 : v6.toNat = 7 := alloc_add_exact hv5 hv0 (by omega)
  let v7 := (v6) + (v6)
  have hv7 : v7.toNat = 14 := alloc_add_exact hv6 hv6 (by omega)
  let v8 := (v7) + (v0)
  have hv8 : v8.toNat = 15 := alloc_add_exact hv7 hv0 (by omega)
  let v9 := (v8) + (v8)
  have hv9 : v9.toNat = 30 := alloc_add_exact hv8 hv8 (by omega)
  let v10 := (v9) + (v0)
  have hv10 : v10.toNat = 31 := alloc_add_exact hv9 hv0 (by omega)
  let v11 := (v10) + (v10)
  have hv11 : v11.toNat = 62 := alloc_add_exact hv10 hv10 (by omega)
  let v12 := (v11) + (v11)
  have hv12 : v12.toNat = 124 := alloc_add_exact hv11 hv11 (by omega)
  let v13 := (v12) + (v0)
  have hv13 : v13.toNat = 125 := alloc_add_exact hv12 hv0 (by omega)
  let v14 := (v13) + (v13)
  have hv14 : v14.toNat = 250 := alloc_add_exact hv13 hv13 (by omega)
  let v15 := (v14) + (v0)
  have hv15 : v15.toNat = 251 := alloc_add_exact hv14 hv0 (by omega)
  let v16 := (v15) + (v15)
  have hv16 : v16.toNat = 502 := alloc_add_exact hv15 hv15 (by omega)
  let v17 := (v16) + (v0)
  have hv17 : v17.toNat = 503 := alloc_add_exact hv16 hv0 (by omega)
  let v18 := (v17) + (v17)
  have hv18 : v18.toNat = 1006 := alloc_add_exact hv17 hv17 (by omega)
  let v19 := (v18) + (v0)
  have hv19 : v19.toNat = 1007 := alloc_add_exact hv18 hv0 (by omega)
  let v20 := (v19) + (v19)
  have hv20 : v20.toNat = 2014 := alloc_add_exact hv19 hv19 (by omega)
  let v21 := (v20) + (v20)
  have hv21 : v21.toNat = 4028 := alloc_add_exact hv20 hv20 (by omega)
  let v22 := (v21) + (v0)
  have hv22 : v22.toNat = 4029 := alloc_add_exact hv21 hv0 (by omega)
  let v23 := (v22) + (v22)
  have hv23 : v23.toNat = 8058 := alloc_add_exact hv22 hv22 (by omega)
  let v24 := (v23) + (v23)
  have hv24 : v24.toNat = 16116 := alloc_add_exact hv23 hv23 (by omega)
  let v25 := (v24) + (v0)
  have hv25 : v25.toNat = 16117 := alloc_add_exact hv24 hv0 (by omega)
  let v26 := (v25) + (v25)
  have hv26 : v26.toNat = 32234 := alloc_add_exact hv25 hv25 (by omega)
  let v27 := (v26) + (v0)
  have hv27 : v27.toNat = 32235 := alloc_add_exact hv26 hv0 (by omega)
  let v28 := (v27) + (v27)
  have hv28 : v28.toNat = 64470 := alloc_add_exact hv27 hv27 (by omega)
  let v29 := (v28) + (v28)
  have hv29 : v29.toNat = 128940 := alloc_add_exact hv28 hv28 (by omega)
  let v30 := (v29) + (v0)
  have hv30 : v30.toNat = 128941 := alloc_add_exact hv29 hv0 (by omega)
  let v31 := (v30) + (v30)
  have hv31 : v31.toNat = 257882 := alloc_add_exact hv30 hv30 (by omega)
  let v32 := (v31) + (v0)
  have hv32 : v32.toNat = 257883 := alloc_add_exact hv31 hv0 (by omega)
  let v33 := (v32) + (v32)
  have hv33 : v33.toNat = 515766 := alloc_add_exact hv32 hv32 (by omega)
  let v34 := (1 : BitVec (wordLength n b))
  have hv34 : v34.toNat = 1 := BitVec.toNat_one hw
  let v35 := (v34) + (v34)
  have hv35 : v35.toNat = 2 := alloc_add_exact hv34 hv34 (by omega)
  let v36 := (v35) + (v0)
  have hv36 : v36.toNat = 3 := alloc_add_exact hv35 hv0 (by omega)
  let v37 := (v36) + (v36)
  have hv37 : v37.toNat = 6 := alloc_add_exact hv36 hv36 (by omega)
  let v38 := (v37) + (v0)
  have hv38 : v38.toNat = 7 := alloc_add_exact hv37 hv0 (by omega)
  let v39 := (v38) + (v38)
  have hv39 : v39.toNat = 14 := alloc_add_exact hv38 hv38 (by omega)
  let v40 := (v39) + (v0)
  have hv40 : v40.toNat = 15 := alloc_add_exact hv39 hv0 (by omega)
  let v41 := (v40) + (v40)
  have hv41 : v41.toNat = 30 := alloc_add_exact hv40 hv40 (by omega)
  let v42 := (v41) + (v41)
  have hv42 : v42.toNat = 60 := alloc_add_exact hv41 hv41 (by omega)
  let v43 := (v42) + (v0)
  have hv43 : v43.toNat = 61 := alloc_add_exact hv42 hv0 (by omega)
  let v44 := (v43) + (v43)
  have hv44 : v44.toNat = 122 := alloc_add_exact hv43 hv43 (by omega)
  let v45 := (v44) + (v44)
  have hv45 : v45.toNat = 244 := alloc_add_exact hv44 hv44 (by omega)
  let v46 := (v45) + (v45)
  have hv46 : v46.toNat = 488 := alloc_add_exact hv45 hv45 (by omega)
  let v47 := (v46) + (v46)
  have hv47 : v47.toNat = 976 := alloc_add_exact hv46 hv46 (by omega)
  let v48 := (v47) + (v47)
  have hv48 : v48.toNat = 1952 := alloc_add_exact hv47 hv47 (by omega)
  let v49 := (v48) + (v0)
  have hv49 : v49.toNat = 1953 := alloc_add_exact hv48 hv0 (by omega)
  let v50 := (v49) + (v49)
  have hv50 : v50.toNat = 3906 := alloc_add_exact hv49 hv49 (by omega)
  let v51 := (v50) + (v50)
  have hv51 : v51.toNat = 7812 := alloc_add_exact hv50 hv50 (by omega)
  let v52 := (v51) + (v51)
  have hv52 : v52.toNat = 15624 := alloc_add_exact hv51 hv51 (by omega)
  let v53 := (v52) + (v0)
  have hv53 : v53.toNat = 15625 := alloc_add_exact hv52 hv0 (by omega)
  let v54 := (v53) + (v53)
  have hv54 : v54.toNat = 31250 := alloc_add_exact hv53 hv53 (by omega)
  let v55 := (v54) + (v54)
  have hv55 : v55.toNat = 62500 := alloc_add_exact hv54 hv54 (by omega)
  let v56 := (v55) + (v55)
  have hv56 : v56.toNat = 125000 := alloc_add_exact hv55 hv55 (by omega)
  let v57 := (v56) + (v56)
  have hv57 : v57.toNat = 250000 := alloc_add_exact hv56 hv56 (by omega)
  let v58 := (v57) + (v57)
  have hv58 : v58.toNat = 500000 := alloc_add_exact hv57 hv57 (by omega)
  let v59 := (v58) + (v58)
  have hv59 : v59.toNat = 1000000 := alloc_add_exact hv58 hv58 (by omega)
  let v60 := (v33) * (m 126)
  have hv60 : v60.toNat = 515766*n := route_mul_exact hv33 count (by omega)
  let v61 := (v60) / (v59)
  have hv61 : v61.toNat = L := route_div_exact hv60 hv59
  let v62 := (v0) <<< (v61)
  have hv62 : v62.toNat = 2^L := by simpa only [Nat.one_mul] using route_shift_exact hv0 hv61 (by omega : 1*2^L<2^wordLength n b)
  let v63 := (m 126) * (m 126)
  have hv63 : v63.toNat = n^2 := by simpa only [Nat.pow_two] using route_mul_exact count count (by simpa only [Nat.pow_two] using quadRoom)
  let v64 := (v0) + (v0)
  have hv64 : v64.toNat = 2 := alloc_add_exact hv0 hv0 (by omega)
  let v65 := (v64) + (v0)
  have hv65 : v65.toNat = 3 := alloc_add_exact hv64 hv0 (by omega)
  let v66 := (v63) / (v65)
  have hv66 : v66.toNat = n^2/3 := route_div_exact hv63 hv65
  let v67 := (v61) + (v0)
  have hv67 : v67.toNat = L+1 := alloc_add_exact hv61 hv0 (by omega)
  let v68 := (v67) * (v66)
  have hv68 : v68.toNat = (L+1)*(n^2/3) := route_mul_exact hv67 hv66 halfRoom
  let v69 := (v68) + (v68)
  have hv69 : v69.toNat = Stage49.Randomness.attempts n L := by
    have a := alloc_add_exact hv68 hv68 twiceRoom
    change (v68+v68).toNat = Stage49.Randomness.attempts n L
    simpa only [Stage49.Randomness.attempts,Nat.mul_assoc,Nat.two_mul,Nat.add_mul] using a
  let v70 := (v0) - (v0)
  have hv70 : v70.toNat = 0 := route_sub_exact hv0 hv0 (by decide)
  let v71 := (v0) + (v1)
  have hv71 : v71.toNat = 1 := alloc_add_exact hv0 hv1 (by omega)
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := sub (i:=83) (a:=82) (b:=82) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := one (i:=45) t2 (e 2 (by decide)) rfl
  have t4 := add (i:=45) (a:=45) (b:=45) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=45) (a:=45) (b:=82) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := add (i:=45) (a:=45) (b:=45) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  have t7 := add (i:=45) (a:=45) (b:=82) t6 (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := add (i:=45) (a:=45) (b:=45) t7 (e 7 (by decide)) rfl (by decide) (by decide)
  have t9 := add (i:=45) (a:=45) (b:=82) t8 (e 8 (by decide)) rfl (by decide) (by decide)
  have t10 := add (i:=45) (a:=45) (b:=45) t9 (e 9 (by decide)) rfl (by decide) (by decide)
  have t11 := add (i:=45) (a:=45) (b:=82) t10 (e 10 (by decide)) rfl (by decide) (by decide)
  have t12 := add (i:=45) (a:=45) (b:=45) t11 (e 11 (by decide)) rfl (by decide) (by decide)
  have t13 := add (i:=45) (a:=45) (b:=45) t12 (e 12 (by decide)) rfl (by decide) (by decide)
  have t14 := add (i:=45) (a:=45) (b:=82) t13 (e 13 (by decide)) rfl (by decide) (by decide)
  have t15 := add (i:=45) (a:=45) (b:=45) t14 (e 14 (by decide)) rfl (by decide) (by decide)
  have t16 := add (i:=45) (a:=45) (b:=82) t15 (e 15 (by decide)) rfl (by decide) (by decide)
  have t17 := add (i:=45) (a:=45) (b:=45) t16 (e 16 (by decide)) rfl (by decide) (by decide)
  have t18 := add (i:=45) (a:=45) (b:=82) t17 (e 17 (by decide)) rfl (by decide) (by decide)
  have t19 := add (i:=45) (a:=45) (b:=45) t18 (e 18 (by decide)) rfl (by decide) (by decide)
  have t20 := add (i:=45) (a:=45) (b:=82) t19 (e 19 (by decide)) rfl (by decide) (by decide)
  have t21 := add (i:=45) (a:=45) (b:=45) t20 (e 20 (by decide)) rfl (by decide) (by decide)
  have t22 := add (i:=45) (a:=45) (b:=45) t21 (e 21 (by decide)) rfl (by decide) (by decide)
  have t23 := add (i:=45) (a:=45) (b:=82) t22 (e 22 (by decide)) rfl (by decide) (by decide)
  have t24 := add (i:=45) (a:=45) (b:=45) t23 (e 23 (by decide)) rfl (by decide) (by decide)
  have t25 := add (i:=45) (a:=45) (b:=45) t24 (e 24 (by decide)) rfl (by decide) (by decide)
  have t26 := add (i:=45) (a:=45) (b:=82) t25 (e 25 (by decide)) rfl (by decide) (by decide)
  have t27 := add (i:=45) (a:=45) (b:=45) t26 (e 26 (by decide)) rfl (by decide) (by decide)
  have t28 := add (i:=45) (a:=45) (b:=82) t27 (e 27 (by decide)) rfl (by decide) (by decide)
  have t29 := add (i:=45) (a:=45) (b:=45) t28 (e 28 (by decide)) rfl (by decide) (by decide)
  have t30 := add (i:=45) (a:=45) (b:=45) t29 (e 29 (by decide)) rfl (by decide) (by decide)
  have t31 := add (i:=45) (a:=45) (b:=82) t30 (e 30 (by decide)) rfl (by decide) (by decide)
  have t32 := add (i:=45) (a:=45) (b:=45) t31 (e 31 (by decide)) rfl (by decide) (by decide)
  have t33 := add (i:=45) (a:=45) (b:=82) t32 (e 32 (by decide)) rfl (by decide) (by decide)
  have t34 := add (i:=45) (a:=45) (b:=45) t33 (e 33 (by decide)) rfl (by decide) (by decide)
  have t35 := one (i:=46) t34 (e 34 (by decide)) rfl
  have t36 := add (i:=46) (a:=46) (b:=46) t35 (e 35 (by decide)) rfl (by decide) (by decide)
  have t37 := add (i:=46) (a:=46) (b:=82) t36 (e 36 (by decide)) rfl (by decide) (by decide)
  have t38 := add (i:=46) (a:=46) (b:=46) t37 (e 37 (by decide)) rfl (by decide) (by decide)
  have t39 := add (i:=46) (a:=46) (b:=82) t38 (e 38 (by decide)) rfl (by decide) (by decide)
  have t40 := add (i:=46) (a:=46) (b:=46) t39 (e 39 (by decide)) rfl (by decide) (by decide)
  have t41 := add (i:=46) (a:=46) (b:=82) t40 (e 40 (by decide)) rfl (by decide) (by decide)
  have t42 := add (i:=46) (a:=46) (b:=46) t41 (e 41 (by decide)) rfl (by decide) (by decide)
  have t43 := add (i:=46) (a:=46) (b:=46) t42 (e 42 (by decide)) rfl (by decide) (by decide)
  have t44 := add (i:=46) (a:=46) (b:=82) t43 (e 43 (by decide)) rfl (by decide) (by decide)
  have t45 := add (i:=46) (a:=46) (b:=46) t44 (e 44 (by decide)) rfl (by decide) (by decide)
  have t46 := add (i:=46) (a:=46) (b:=46) t45 (e 45 (by decide)) rfl (by decide) (by decide)
  have t47 := add (i:=46) (a:=46) (b:=46) t46 (e 46 (by decide)) rfl (by decide) (by decide)
  have t48 := add (i:=46) (a:=46) (b:=46) t47 (e 47 (by decide)) rfl (by decide) (by decide)
  have t49 := add (i:=46) (a:=46) (b:=46) t48 (e 48 (by decide)) rfl (by decide) (by decide)
  have t50 := add (i:=46) (a:=46) (b:=82) t49 (e 49 (by decide)) rfl (by decide) (by decide)
  have t51 := add (i:=46) (a:=46) (b:=46) t50 (e 50 (by decide)) rfl (by decide) (by decide)
  have t52 := add (i:=46) (a:=46) (b:=46) t51 (e 51 (by decide)) rfl (by decide) (by decide)
  have t53 := add (i:=46) (a:=46) (b:=46) t52 (e 52 (by decide)) rfl (by decide) (by decide)
  have t54 := add (i:=46) (a:=46) (b:=82) t53 (e 53 (by decide)) rfl (by decide) (by decide)
  have t55 := add (i:=46) (a:=46) (b:=46) t54 (e 54 (by decide)) rfl (by decide) (by decide)
  have t56 := add (i:=46) (a:=46) (b:=46) t55 (e 55 (by decide)) rfl (by decide) (by decide)
  have t57 := add (i:=46) (a:=46) (b:=46) t56 (e 56 (by decide)) rfl (by decide) (by decide)
  have t58 := add (i:=46) (a:=46) (b:=46) t57 (e 57 (by decide)) rfl (by decide) (by decide)
  have t59 := add (i:=46) (a:=46) (b:=46) t58 (e 58 (by decide)) rfl (by decide) (by decide)
  have t60 := add (i:=46) (a:=46) (b:=46) t59 (e 59 (by decide)) rfl (by decide) (by decide)
  have t61 := mul (i:=45) (a:=45) (b:=126) t60 (e 60 (by decide)) rfl (by decide) (by decide)
  have t62 := prep_div (i:=45) (a:=45) (b:=46) t61 (e 61 (by decide)) rfl (by decide) (by decide)
  have t63 := alloc_shl (i:=0) (a:=82) (b:=45) t62 (e 62 (by decide)) rfl (by decide) (by decide)
  have t64 := mul (i:=46) (a:=126) (b:=126) t63 (e 63 (by decide)) rfl (by decide) (by decide)
  have t65 := add (i:=47) (a:=82) (b:=82) t64 (e 64 (by decide)) rfl (by decide) (by decide)
  have t66 := add (i:=47) (a:=47) (b:=82) t65 (e 65 (by decide)) rfl (by decide) (by decide)
  have t67 := prep_div (i:=46) (a:=46) (b:=47) t66 (e 66 (by decide)) rfl (by decide) (by decide)
  have t68 := add (i:=48) (a:=45) (b:=82) t67 (e 67 (by decide)) rfl (by decide) (by decide)
  have t69 := mul (i:=1) (a:=48) (b:=46) t68 (e 68 (by decide)) rfl (by decide) (by decide)
  have t70 := add (i:=1) (a:=1) (b:=1) t69 (e 69 (by decide)) rfl (by decide) (by decide)
  have t71 := sub (i:=2) (a:=82) (b:=82) t70 (e 70 (by decide)) rfl (by decide) (by decide)
  have t72 := add (i:=3) (a:=82) (b:=83) t71 (e 71 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t72,⟨?_,?_,?_,?_,primeRoom⟩,?_,?_,?_⟩
  · simpa [wr,v71,v70,v69,v68,v67,v66,v65,v64,v63,v62,v61,v60,v59,v58,v57,v56,v55,v54,v53,v52,v51,v50,v49,v48,v47,v46,v45,v44,v43,v42,v41,v40,v39,v38,v37,v36,v35,v34,v33,v32,v31,v30,v29,v28,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v10,v9,v8,v7,v6,v5,v4,v3,v2,v1,v0] using hv62
  · simpa [wr,v71,v70,v69,v68,v67,v66,v65,v64,v63,v62,v61,v60,v59,v58,v57,v56,v55,v54,v53,v52,v51,v50,v49,v48,v47,v46,v45,v44,v43,v42,v41,v40,v39,v38,v37,v36,v35,v34,v33,v32,v31,v30,v29,v28,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v10,v9,v8,v7,v6,v5,v4,v3,v2,v1,v0] using hv69
  · simpa [wr,v71,v70,v69,v68,v67,v66,v65,v64,v63,v62,v61,v60,v59,v58,v57,v56,v55,v54,v53,v52,v51,v50,v49,v48,v47,v46,v45,v44,v43,v42,v41,v40,v39,v38,v37,v36,v35,v34,v33,v32,v31,v30,v29,v28,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v10,v9,v8,v7,v6,v5,v4,v3,v2,v1,v0] using hv70
  · simpa [wr,v71,v70,v69,v68,v67,v66,v65,v64,v63,v62,v61,v60,v59,v58,v57,v56,v55,v54,v53,v52,v51,v50,v49,v48,v47,v46,v45,v44,v43,v42,v41,v40,v39,v38,v37,v36,v35,v34,v33,v32,v31,v30,v29,v28,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v10,v9,v8,v7,v6,v5,v4,v3,v2,v1,v0] using hv71
  · simpa [wr,v0] using hv0
  · simp [wr]
  · intro i hi
    simp only [wr,if_neg (show i≠82 by omega),if_neg (show i≠83 by omega),if_neg (show i≠45 by omega),if_neg (show i≠46 by omega),if_neg (show i≠0 by omega),if_neg (show i≠47 by omega),if_neg (show i≠48 by omega),if_neg (show i≠1 by omega),if_neg (show i≠2 by omega),if_neg (show i≠3 by omega)]

/-- Exact phase buffer initialization: the original ordinary dictionary
ends at F; all n shared phase words are stored immediately after it.
The following phase loop starts with j=0 and the same tape cursor. -/
theorem phase_setup_trace51 {F n q : Nat}
    (base : (m 63).toNat*(m 63).toNat+(m 101).toNat=F)
    (size : (m 126).toNat=n) (prime : (m 4).toNat=q)
    (safe : 128≤F) (fence : (m 127).toNat≤F)
    (room : F+n<2^w) (oneNat : (m 82).toNat=1) (zero : m 83=0)
    (e : ∀ i, i<5 → P.getD (p+i) .reject=phaseSetup51.getD i .reject)
    (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 5 ⟨p+5,r,u⟩ ∧
      PhaseInv ρ u F n q r 0 ∧
      (∀ i, i<40 ∨ 43<i → u i=m i) := by
  let prod := m 63*m 63
  have hprod : prod.toNat=(m 63).toNat*(m 63).toNat :=
    route_mul_exact rfl rfl (by omega)
  let addr := prod+m 101
  have haddr : addr.toNat=F := by
    rw [←base]
    exact alloc_add_exact hprod rfl (by omega)
  let stop := addr+m 126
  have hstop : stop.toNat=F+n := alloc_add_exact haddr size room
  have t0 := beginTrace P ρ p r m
  have t1 := add (i:=40) (a:=4) (b:=83) t0 (e 0 (by decide)) rfl (by decide) (by decide)
  have t2 := mul (i:=41) (a:=63) (b:=63) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=41) (a:=41) (b:=101) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=42) (a:=41) (b:=126) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=43) (a:=41) (b:=83) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t5,⟨safe,?_,room,by omega,?_,?_,?_,?_,?_⟩,?_⟩
  · simpa [wr] using fence
  · simpa [wr,addr,prod,zero] using haddr
  · simpa [wr,stop,addr,prod,zero] using hstop
  · simpa [wr,zero] using prime
  · simpa [wr] using oneNat
  · intro i hi; omega
  · intro i hi
    simp only [wr,if_neg (show i≠40 by omega),if_neg (show i≠41 by omega),
      if_neg (show i≠42 by omega),if_neg (show i≠43 by omega)]

#print axioms primary_setup_trace51
#print axioms phase_setup_trace51


/-- The actual 97-word randomized prefix, including the accepted primary
prime and the entire shared phase bank. The prefix and tail are literal
instruction lists, and every step belongs to the same source program.
The first-success hypotheses specify exactly the sampler event; they
do not assume a machine execution. -/
theorem alias_primary_trace51 {n b : Nat} (pre tail : List Instr)
    (ρ m : Mem (wordLength n b)) (r j F : Nat)
    (hn : 1024≤n) (count : (m 126).toNat=n)
    (base : (m 63).toNat*(m 63).toNat+(m 101).toNat=F)
    (safe : 128≤F) (fence : (m 127).toNat≤F)
    (room : F+n<2^wordLength n b)
    (hj : j<Stage49.Randomness.attempts n (Stage49.Randomness.primary n))
    (hbad : ∀ i, i<j → Stage49.Randomness.primeTest (Stage49.Randomness.primary n)
      ((ρ (r+i)).toNat%2^Stage49.Randomness.primary n)=false)
    (hok : Stage49.Randomness.primeTest (Stage49.Randomness.primary n)
      ((ρ (r+j)).toNat%2^Stage49.Randomness.primary n)=true) :
    let p := pre.length
    let P := pre ++ (aliasPrimaryCode p ++ tail)
    let L := Stage49.Randomness.primary n
    let q := Stage49.Randomness.candidate L ((ρ (r+j)).toNat%2^L)
    ∃ t≤72+(12+6*Stage49.Randomness.rootCap L)*(j+1)+5+5*n, ∃ u,
      Traced P ρ ⟨p,r,m⟩ t ⟨p+97,r+j+1+n,u⟩ ∧
      PhaseInv ρ u F n q (r+j+1) n ∧
      (∀ i, (7≤i ∧ i<40) ∨ (48<i ∧ i<82) ∨ 83<i →
        (i<F ∨ F+n≤i) → u i=m i) := by
  dsimp only
  let p := pre.length
  let P := pre ++ (aliasPrimaryCode p ++ tail)
  let L := Stage49.Randomness.primary n
  let q := Stage49.Randomness.candidate L ((ρ (r+j)).toNat%2^L)
  let primePre := pre ++ primarySetup51
  let primeTail := phaseSetup51 ++ (phaseFill51 (p+92) ++ tail)
  have plen : primePre.length=p+72 := by
    simp only [primePre,List.length_append,primarySetup51_length,p]
  have form : P=pre ++ (primarySetup51 ++ (Stage49.Randomness.primeCode (p+72) ++
      (phaseSetup51 ++ (phaseFill51 (p+92) ++ tail)))) := by
    simp only [P,aliasPrimaryCode,List.append_assoc]
  have eqPrime : P=Stage49.Randomness.splice primePre Stage49.Randomness.primeCode primeTail := by
    rw [form]
    simp only [Stage49.Randomness.splice,primePre,primeTail,plen,List.append_assoc]
  have es : ∀ i, i<72 → P.getD (p+i) .reject=primarySetup51.getD i .reject := by
    intro i hi
    rw [form]
    exact fixed_loc pre _ _ p i rfl (by rw [primarySetup51_length]; exact hi)
  obtain ⟨a,ts,state,oneA,zeroA,fs⟩ := primary_setup_trace51 (ρ:=ρ) hn count es r
  obtain ⟨k,hk,v,tp,_,fp,qv⟩ :=
    prime_success_trace primePre primeTail state hj r hbad hok
  rw [←eqPrime,plen] at tp
  have tp' : Traced P ρ ⟨p+72,r,a⟩ k ⟨p+87,r+j+1,v⟩ := by
    simpa only [show p+72+15=p+87 by omega] using tp
  have keep (i : Nat) (hi : (7≤i ∧ i<45) ∨ (48<i ∧ i<82) ∨ 83<i) :
      v i=m i := (fp i (by omega)).trans (fs i hi)
  let phasePre := primePre ++ Stage49.Randomness.primeCode (p+72)
  have plen2 : phasePre.length=p+87 := by
    simp only [phasePre,List.length_append,plen,
      show (Stage49.Randomness.primeCode (p+72)).length=15 from rfl] <;> omega
  have form2 : P=phasePre ++ (phaseSetup51 ++ (phaseFill51 (p+92) ++ tail)) := by
    rw [form]
    simp only [phasePre,primePre,List.append_assoc]
  have ep : ∀ i, i<5 → P.getD (p+87+i) .reject=phaseSetup51.getD i .reject := by
    intro i hi
    rw [form2]
    exact fixed_loc phasePre _ _ (p+87) i plen2 hi
  have bv : (v 63).toNat*(v 63).toNat+(v 101).toNat=F := by
    rw [keep 63 (by decide),keep 101 (by decide)]
    exact base
  have nv : (v 126).toNat=n := by rw [keep 126 (by decide)]; exact count
  have fv : (v 127).toNat≤F := by rw [keep 127 (by decide)]; exact fence
  have ov : (v 82).toNat=1 := by rw [fp 82 (by decide)]; exact oneA
  have zv : v 83=0 := by rw [fp 83 (by decide)]; exact zeroA
  obtain ⟨z,tz,init,fz⟩ :=
    phase_setup_trace51 (ρ:=ρ) bv nv qv safe fv room ov zv ep (r+j+1)
  have tz' : Traced P ρ ⟨p+87,r+j+1,v⟩ 5 ⟨p+92,r+j+1,z⟩ := by
    simpa only [show p+87+5=p+92 by omega] using tz
  have ef : PhaseAt P (p+92) := by
    intro i hi
    have eq : P=(phasePre++phaseSetup51) ++ (phaseFill51 (p+92) ++ tail) := by
      rw [form2]; simp only [List.append_assoc]
    rw [eq]
    exact fixed_loc _ _ _ (p+92) i (by
      rw [List.length_append,plen2,show phaseSetup51.length=5 from rfl]) hi
  obtain ⟨u,tu,fin,fu⟩ := phase_all51 init ef
  have tu' : Traced P ρ ⟨p+92,r+j+1,z⟩ (5*n) ⟨p+97,r+j+1+n,u⟩ := by
    simpa only [Nat.add_zero,Nat.sub_zero,if_pos (show 0<n by omega),
      show p+92+5=p+97 by omega] using tu
  refine ⟨72+k+5+5*n,by omega,u,((ts.join tp').join tz').join tu',fin,?_⟩
  intro i hi hout
  exact (fu i (by omega) (by omega) hout).trans
    ((fz i (by omega)).trans (keep i (by omega)))

#print axioms alias_primary_trace51


/-- Frozen secondary-prime trial setup. No new random draws.
    Register 23 is the actual remaining alias fuel. The exact reference
    debit is 1+n^3*(1+rootCap(secondary n)); the first unit is the
    trial, the remainder is the prime-search reserve, regardless of
    how many proposals are consumed. Reject before drawing on shortage.
    Preserves the shared primary prime and phase bank. -/
def secondarySetup51 (p : Nat) : List Instr := [
  .one 45, .add 45 45 45, .add 45 45 45,
  .add 45 45 45, .add 45 45 45, .add 45 45 82,
  .add 45 45 45, .add 45 45 45, .add 45 45 82,
  .add 45 45 45, .add 45 45 82, .add 45 45 45,
  .add 45 45 82, .add 45 45 45, .add 45 45 45,
  .add 45 45 82, .add 45 45 45, .add 45 45 82,
  .add 45 45 45, .add 45 45 82, .add 45 45 45,
  .add 45 45 82, .add 45 45 45, .add 45 45 82,
  .add 45 45 45, .add 45 45 82, .add 45 45 45,
  .add 45 45 45, .add 45 45 82, .add 45 45 45,
  .one 46, .add 46 46 46, .add 46 46 46,
  .add 46 46 46, .add 46 46 82, .add 46 46 46,
  .add 46 46 82, .add 46 46 46, .add 46 46 46,
  .add 46 46 46, .add 46 46 46, .add 46 46 82,
  .add 46 46 46, .add 46 46 46, .add 46 46 46,
  .add 46 46 82, .add 46 46 46, .add 46 46 46,
  .add 46 46 82, .add 46 46 46, .add 46 46 82,
  .add 46 46 46, .add 46 46 46, .add 46 46 82,
  .add 46 46 46, .add 46 46 46, .add 46 46 46,
  .add 46 46 46, .add 46 46 46, .add 46 46 46,
  .add 46 46 46, .mul 45 45 126, .div 45 45 46,
  .shl 0 82 45, .mul 46 126 126, .add 47 82 82,
  .add 47 47 82, .div 46 46 47, .add 48 45 82,
  .mul 1 48 46, .add 1 1 1, .add 2 83 83,
  .add 3 82 83, .add 47 82 82, .add 44 45 47,
  .div 44 44 47, .shl 44 82 44, .add 44 44 82,
  .mul 46 126 126, .mul 46 46 126, .mul 44 44 46,
  .add 44 44 82, .blt 23 44 (p+85), .sub 23 23 44,
  .blt 83 82 (p+86), .reject
]

/-- One shift word is drawn even if the resulting y is at least the
    accepted prime. The caller must skip that trial, not compact its
    random alphabet. Outputs: secondary prime 47 and shift 48. -/
def secondaryShift51 : List Instr :=
  [.add 47 4 83,.add 48 0 0,.rand 44,.rem 48 44 48]

def aliasSecondaryCode51 (p : Nat) : List Instr :=
  secondarySetup51 p ++ (Stage49.Randomness.primeCode (p+86) ++ secondaryShift51)

theorem secondarySetup51_length (p : Nat) : (secondarySetup51 p).length=86 := rfl
theorem aliasSecondaryCode51_length (p : Nat) : (aliasSecondaryCode51 p).length=105 := rfl

section SecondaryShift
open Stage49.Machine Stage49.Recovery Stage49.Lock
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}

/-- Actual shift draw at the end of a successful secondary prime search.
    Same physical word, no rejection or re-draw of y>=q. -/
theorem secondary_shift_trace51 {L q k : Nat}
    (state : Stage49.Randomness.PrimeState m L k)
    (prime : (m 4).toNat=q) (zero : m 83=0)
    (e : ∀ i, i<4 → P.getD (p+i) .reject=secondaryShift51.getD i .reject)
    (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 4 ⟨p+4,r+1,u⟩ ∧
      (u 47).toNat=q ∧ (u 48).toNat=(ρ r).toNat%2^(L+1) ∧
      (∀ i, i≠44 → i≠47 → i≠48 → u i=m i) := by
  have room := state.room
  have a := add (i:=47) (a:=4) (b:=83) (beginTrace P ρ p r m)
    (e 0 (by decide)) rfl (by decide) (by decide)
  have b := add (i:=48) (a:=0) (b:=0) a (e 1 (by decide)) rfl (by decide) (by decide)
  let v := wr (wr m 47 (m 4+m 83)) 48 (m 0+m 0)
  have b' : Traced P ρ ⟨p,r,m⟩ 2 ⟨p+2,r,v⟩ := b
  have c := Stage50.Opening.draw (ρ:=ρ) (m:=v) (r:=r)
    (e 2 (by decide)) (by decide)
  have c' := b'.join c
  have d := prep_rem (i:=48) (a:=44) (b:=48) c' (e 3 (by decide)) rfl (by decide) (by decide)
  have modval : (m 0+m 0).toNat=2^(L+1) := by
    rw [Nat.pow_succ]
    simpa only [Nat.mul_two] using alloc_add_exact state.modulus state.modulus (by omega)
  refine ⟨_,d,?_,?_,?_⟩
  · simpa [v,wr,zero] using prime
  · change (ρ r%(m 0+m 0)).toNat=_
    rw [BitVec.toNat_umod,modval]
  · intro i h44 h47 h48
    simp [v,wr,h44,h47,h48]

#print axioms secondary_shift_trace51
end SecondaryShift
#print axioms secondarySetup51_length
#print axioms aliasSecondaryCode51_length

end Stage51.Composition
