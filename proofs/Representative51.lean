import Arena51

/-! Indexed representatives from an already built ordinary dictionary.
    The original enumeration has one entry per local mask. For each
    occupied key, the existing sparse inverse gives the live dense index.
    This pass writes that mask to a parallel dense representative bank.
    It does not clear the universe, rebuild a dictionary, or draw a word. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Dictionary (store)
open Stage51.Lookup (Bank)
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m : Mem w}

def representativeLoop (p : Nat) : List Instr :=
  [.load 110 105,.add 111 108 110,.load 111 111,.add 112 109 111,
    .store 112 106,.add 105 105 82,.add 106 106 82,.blt 105 107 p]

def RepresentativeAt (P : List Instr) (p : Nat) : Prop :=
  ∀ i, i < 8 → P.getD (p+i) .reject = (representativeLoop p).getD i .reject

def RepresentativeFrame (m u : Mem w) (R L : Nat) : Prop :=
  ∀ i, (i < 105 ∨ 112 < i) → (i < R ∨ R+L ≤ i) → u i = m i

structure RepresentativeInv (m : Mem w) (E D S U R K j : Nat)
    (f : Nat → Nat) (l : List Nat) : Prop where
  bank : Bank m D S U l
  srcLo : 128 ≤ E
  srcEnd : E+K ≤ D
  separate : S+U ≤ R
  room : R+l.length < 2^w
  bound : j ≤ K
  ptr : (m 105).toNat = E+j
  index : (m 106).toNat = j
  finish : (m 107).toNat = E+K
  sparse : (m 108).toNat = S
  base : (m 109).toNat = R
  one : (m 82).toNat = 1
  source : ∀ i, i < K → (m (E+i)).toNat = f i
  coverage : ∀ i, i < K → f i ∈ l
  reps : ∀ k v, l[k]? = some v → (∃ i, i < j ∧ f i = v) →
    (m (R+k)).toNat < j ∧ f (m (R+k)).toNat = v

theorem representative_iter {E D S U R K j : Nat} {f : Nat → Nat} {l : List Nat}
    (h : RepresentativeInv m E D S U R K j f l) (hj : j < K)
    (e : RepresentativeAt P p) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 8 ⟨if j+1 < K then p else p+8,r,u⟩ ∧
      RepresentativeInv u E D S U R K (j+1) f l ∧
      RepresentativeFrame m u R l.length := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (h.coverage j hj)
  have klt := (List.getElem?_eq_some_iff.mp hk).choose
  have keylt := h.bank.keys k (f j) hk
  have hidx := h.bank.index k (f j) hk
  have hlo := h.srcLo
  have hsrc := h.srcEnd
  have hsep := h.separate
  have hroom := h.room
  have hD := h.bank.space
  have hsafe := h.bank.safe
  have hfence := h.bank.fence
  have hsroom := h.bank.room
  have hkey : (m (E+j)).toNat = f j := h.source j hj
  have haddr1 : (m 108 + m (E+j)).toNat = S+f j :=
    alloc_add_exact h.sparse hkey (by omega)
  have haddr2 : (m 109 + m (S+f j)).toNat = R+k :=
    alloc_add_exact h.base hidx (by omega)
  have hptr : (m 105+m 82).toNat = E+j+1 :=
    alloc_add_exact h.ptr h.one (by omega)
  have hind : (m 106+m 82).toNat = j+1 :=
    alloc_add_exact h.index h.one (by omega)
  have t0 := beginTrace P ρ p r m
  have t1 := load (i:=110) (a:=105) t0 (e 0 (by decide)) rfl (by decide)
    (by rw [h.ptr]; omega)
  let v1 := wr m 110 (m (E+j))
  have t1' : Traced P ρ ⟨p,r,m⟩ 1 ⟨p+1,r,v1⟩ := by
    simpa only [h.ptr,v1] using t1
  have t2 := add (i:=111) (a:=108) (b:=110) t1' (e 1 (by decide)) rfl (by decide) (by decide)
  let v2 := wr v1 111 (m 108+m (E+j))
  have t2' : Traced P ρ ⟨p,r,m⟩ 2 ⟨p+2,r,v2⟩ := t2
  have a1 : (v2 111).toNat = S+f j := by simpa [v2,wr] using haddr1
  have t3 := load (i:=111) (a:=111) t2' (e 2 (by decide)) rfl (by decide)
    (by rw [a1]; omega)
  have src1 : v2 (S+f j) = m (S+f j) := by
    simp [v2,v1,wr,show S+f j ≠ 110 by omega,show S+f j ≠ 111 by omega]
  let v3 := wr v2 111 (m (S+f j))
  have t3' : Traced P ρ ⟨p,r,m⟩ 3 ⟨p+3,r,v3⟩ := by
    simpa only [a1,src1,v3] using t3
  have t4 := add (i:=112) (a:=109) (b:=111) t3' (e 3 (by decide)) rfl (by decide) (by decide)
  let v4 := wr v3 112 (m 109+m (S+f j))
  have t4' : Traced P ρ ⟨p,r,m⟩ 4 ⟨p+4,r,v4⟩ := t4
  have a2 : (v4 112).toNat = R+k := by simpa [v4,wr] using haddr2
  have f127 : v4 127 = m 127 := by simp [v4,v3,v2,v1,wr]
  have t5 := store (a:=112) (b:=106) t4' (e 4 (by decide)) (by decide) (by decide)
    (by rw [a2,f127]; omega) (by rw [a2]; omega)
  let v5 := wr v4 (R+k) (m 106)
  have t5' : Traced P ρ ⟨p,r,m⟩ 5 ⟨p+5,r,v5⟩ := by
    simpa only [a2,v5,show v4 106 = m 106 by simp [v4,v3,v2,v1,wr]] using t5
  have t6 := add (i:=105) (a:=105) (b:=82) t5' (e 5 (by decide)) rfl (by decide) (by decide)
  let v6 := wr v5 105 (m 105+m 82)
  have t6' : Traced P ρ ⟨p,r,m⟩ 6 ⟨p+6,r,v6⟩ := by
    simpa [v6,v5,v4,v3,v2,v1,wr,show 105 ≠ R+k by omega,show 82 ≠ R+k by omega] using t6
  have t7 := add (i:=106) (a:=106) (b:=82) t6' (e 6 (by decide)) rfl (by decide) (by decide)
  let u := wr v6 106 (m 106+m 82)
  have t7' : Traced P ρ ⟨p,r,m⟩ 7 ⟨p+7,r,u⟩ := by
    simpa [u,v6,v5,v4,v3,v2,v1,wr,show 106 ≠ R+k by omega,show 82 ≠ R+k by omega] using t7
  have fr (i : Nat) (ha : i < 105 ∨ 112 < i) (hb : i ≠ R+k) : u i = m i := by
    simp [u,v6,v5,v4,v3,v2,v1,wr,hb,show i ≠ 105 by omega,
      show i ≠ 106 by omega,show i ≠ 110 by omega,show i ≠ 111 by omega,show i ≠ 112 by omega]
  have frame : RepresentativeFrame m u R l.length := by
    intro i ha hb
    exact fr i ha (by omega)
  have hit : (u (R+k)).toNat = j := by
    simpa [u,v6,v5,wr,show R+k ≠ 105 by omega,show R+k ≠ 106 by omega] using h.index
  have up : (u 105).toNat = E+(j+1) := by simpa [u,v6,wr,Nat.add_assoc] using hptr
  have ui : (u 106).toNat = j+1 := by simpa [u,wr] using hind
  have finish : (u 107).toNat = E+K := by
    simp [u,v6,v5,v4,v3,v2,v1,wr,show 107 ≠ R+k by omega,h.finish]
  have sparse : (u 108).toNat = S := by
    simp [u,v6,v5,v4,v3,v2,v1,wr,show 108 ≠ R+k by omega,h.sparse]
  have base : (u 109).toNat = R := by
    simp [u,v6,v5,v4,v3,v2,v1,wr,show 109 ≠ R+k by omega,h.base]
  have t8 := branch (a:=105) (b:=107) (i:=p) t7' (e 7 (by decide)) (by decide) (by decide)
  have cond : u 105 < u 107 ↔ j+1 < K := by rw [BitVec.lt_def,up,finish]; omega
  have eq : (if u 105 < u 107 then p else p+7+1) = (if j+1 < K then p else p+8) := by
    by_cases h' : j+1 < K
    · rw [ite_eq_left (cond.mpr h'),ite_eq_left h']
    · rw [ite_eq_right (mt cond.mp h'),ite_eq_right h']
  rw [eq] at t8
  have bank : Bank u D S U l := by
    refine ⟨hsafe,?_,hsroom,hD,h.bank.keys,?_,?_⟩
    · rw [frame 127 (by decide) (Or.inl (by omega))]; exact hfence
    · intro i v hi
      have ilt := (List.getElem?_eq_some_iff.mp hi).choose
      rw [frame (D+i) (by omega) (Or.inl (by omega))]
      exact h.bank.dense i v hi
    · intro i v hi
      have vl := h.bank.keys i v hi
      rw [frame (S+v) (by omega) (Or.inl (by omega))]
      exact h.bank.index i v hi
  refine ⟨u,t8,⟨bank,hlo,hsrc,hsep,hroom,by omega,up,ui,finish,sparse,base,?_,?_,h.coverage,?_⟩,frame⟩
  · rw [frame 82 (by decide) (Or.inl (by omega))]; exact h.one
  · intro i hi
    rw [frame (E+i) (by omega) (Or.inl (by omega))]
    exact h.source i hi
  · intro i v hi ex
    by_cases he : i = k
    · subst i
      have hv : f j = v := Option.some.inj (hk.symm.trans hi)
      rw [hit]
      exact ⟨by omega,hv⟩
    · have old : ∃ t, t < j ∧ f t = v := by
        obtain ⟨t,ht,et⟩ := ex
        by_cases heq : t = j
        · subst t
          have hk' := h.bank.index i v hi
          rw [←et,hidx] at hk'
          exact False.elim (he hk'.symm)
        · exact ⟨t,by omega,et⟩
      have oh := h.reps i v hi old
      rw [fr (R+i) (by omega) (by omega)]
      exact ⟨by omega,oh.2⟩

theorem representative_all {E D S U R K j : Nat} {f : Nat → Nat} {l : List Nat}
    (h : RepresentativeInv m E D S U R K j f l) (hj : j < K)
    (e : RepresentativeAt P p) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ (8*(K-j)) ⟨p+8,r,u⟩ ∧
      RepresentativeInv u E D S U R K K f l ∧ RepresentativeFrame m u R l.length := by
  suffices main : ∀ q j (m : Mem w), K-j = q → RepresentativeInv m E D S U R K j f l → j < K →
      ∃ u, Traced P ρ ⟨p,r,m⟩ (8*q) ⟨p+8,r,u⟩ ∧
        RepresentativeInv u E D S U R K K f l ∧ RepresentativeFrame m u R l.length
    from main (K-j) j m rfl h hj
  intro q
  induction q with
  | zero => intro j m hd _ hj; omega
  | succ q ih =>
    intro j m hd h hj
    obtain ⟨u,t,inv,fr⟩ := representative_iter h hj e ρ r
    by_cases hn : j+1 < K
    · rw [ite_eq_left hn] at t
      obtain ⟨z,tz,iz,fz⟩ := ih (j+1) u (by omega) inv hn
      refine ⟨z,?_,iz,fun i a b => (fz i a b).trans (fr i a b)⟩
      have ht := t.join tz
      rwa [show 8+8*q=8*(q+1) by omega] at ht
    · rw [ite_eq_right hn] at t
      have he : j+1 = K := by omega
      have hz : q = 0 := by omega
      subst q
      rw [he] at inv
      exact ⟨u,by simpa using t,inv,fr⟩

/-- Every dense key gets a valid local subset mask. Existing inverse
    indices are reused; duplicate enumeration keys merely overwrite a
    representative with another valid one. No initialization premise. -/
theorem representatives_complete {E D S U R K : Nat} {f : Nat → Nat} {l : List Nat}
    (h : RepresentativeInv m E D S U R K 0 f l) (hk : 0 < K)
    (cover : ∀ v ∈ l, ∃ i, i < K ∧ f i = v)
    (e : RepresentativeAt P p) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ (8*K) ⟨p+8,r,u⟩ ∧
      Bank u D S U l ∧ RepresentativeFrame m u R l.length ∧
      (∀ k v, l[k]? = some v → (u (R+k)).toNat < K ∧ f (u (R+k)).toNat = v) := by
  obtain ⟨u,t,inv,fr⟩ := representative_all h hk e ρ r
  refine ⟨u,by simpa only [Nat.sub_zero] using t,inv.bank,fr,?_⟩
  intro k v hv
  exact inv.reps k v hv (cover v (List.mem_iff_getElem?.mpr ⟨k,hv⟩))

#print axioms representative_iter
#print axioms representative_all
#print axioms representatives_complete
end Stage51.Composition
