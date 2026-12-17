import Compose51
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery
open Stage51.Enum
open Stage51.Lookup (Bank)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {w p k A W D S U : Nat} {b : BitVec w} {P : List Instr} {m : Mem w}

/- A strengthened replay of the already checked composition, exposing its full
   frame. The old theorem and all inherited sources remain untouched. -/
theorem enum_compact_framed
    (hk : 1 ≤ k) (hA : 128 ≤ A) (hW : 128 ≤ W) (hWA : W+k ≤ A)
    (hf : (m 127).toNat ≤ A) (hr : A+2^(k+1)+1 < 2^w)
    (r110 : (m 110).toNat = A) (r111 : m 111 = b)
    (r112 : (m 112).toNat = W) (r113 : (m 113).toNat = W+k)
    (one : (m 82).toNat = 1) (zero : m 83 = 0)
    (hAD : A+2^k ≤ D) (hDS : D+2^k ≤ S) (hw : S+U < 2^w)
    (r72 : (m 72).toNat = D) (r73 : (m 73).toNat = S)
    (r80 : (m 80).toNat = A) (r81 : (m 81).toNat = A+2^k)
    (hsmall : ∀ i, i < 2^k → (b+ssum (fun j => m (W+j)) k i).toNat < U)
    (e : EnumAt P p) (c : Stage50.Dictionary.Code P (p+17))
    (ρ : Mem w) (r : Nat) :
    ∃ t ≤ 24*2^k+5*k+5, ∃ z out,
      Traced P ρ ⟨p,r,m⟩ t ⟨p+40,r,z⟩ ∧
      Stage50.Dictionary.Dict z D S U out ∧ out.Nodup ∧
      (∀ v, v ∈ out ↔ ∃ i, i < 2^k ∧ (b+ssum (fun j => m (W+j)) k i).toNat = v) ∧
      (∀ i, i < 2^k → z (A+i) = b+ssum (fun j => m (W+j)) k i) ∧
      (∀ j, j < k → z (W+j) = m (W+j)) ∧
      (∀ i, (i < 70 ∨ 83 < i) → (i < 103 ∨ 109 < i) →
        (i < A ∨ A+2^k ≤ i) → (i < D ∨ S+U ≤ i) → z i = m i) := by
  let f : Nat → BitVec w := fun j => m (W+j)
  let xs : List Nat := (gen b f k).map BitVec.toNat
  have hlen : xs.length = 2^k := by simp [xs, gen_length]
  have hget (i : Nat) (hi : i < 2^k) : xs[i]? = some ((b+ssum f k i).toNat) := by
    simp only [xs, List.getElem?_map, gen_get b f k i hi, Option.map_some]
  obtain ⟨u,te,ue,uf⟩ := enum_trace hk hA hW hWA hf hr r110 r111 r112 r113 one zero e ρ r
  have hload : Loaded u A xs := by
    intro i v hv
    have hi : i < 2^k := by
      have h := (List.getElem?_eq_some_iff.mp hv).choose
      omega
    have hval := Option.some.inj ((hget i hi).symm.trans hv)
    rw [ue i hi]
    exact hval
  have hread : Stage50.Dictionary.Read u A D U xs := by
    refine ⟨hA, by omega, ?_, ?_, hload, ?_⟩
    · rw [uf 80 (by omega) (by omega)]; exact r80
    · rw [uf 81 (by omega) (by omega), hlen]; exact r81
    · intro v hv
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hv
      have hh : i < 2^k := by
        have hh := (List.getElem?_eq_some_iff.mp hi).choose
        omega
      have hval := Option.some.inj ((hget i hh).symm.trans hi)
      rw [← hval]
      exact hsmall i hh
  have hfu : (u 127).toNat ≤ D := by
    rw [uf 127 (by omega) (by omega)]
    omega
  have hd : (u 72).toNat = D := by rw [uf 72 (by omega) (by omega)]; exact r72
  have hs : (u 73).toNat = S := by rw [uf 73 (by omega) (by omega)]; exact r73
  have hc : D+xs.length ≤ S := by omega
  obtain ⟨t,ht,z,out,tz,dz,fz,nd,mem⟩ := Stage50.Dictionary.compact c hread hfu hd hs hw hc ρ r
  refine ⟨6*2^k+5*k+t, by omega, z,out, ?_,dz,nd,?_,?_,?_,?_⟩
  · exact te.join tz
  · intro v
    rw [mem v]
    constructor
    · intro hv
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hv
      have hh : i < 2^k := by
        have hh := (List.getElem?_eq_some_iff.mp hi).choose
        omega
      exact ⟨i,hh,Option.some.inj ((hget i hh).symm.trans hi)⟩
    · rintro ⟨i,hi,hv⟩
      apply List.mem_iff_getElem?.mpr
      exact ⟨i,by rw [hget i hi,hv]⟩
  · intro i hi
    rw [fz (A+i) (by omega) (by omega)]
    exact ue i hi
  · intro j hj
    rw [fz (W+j) (by omega) (by omega),uf (W+j) (by omega) (by omega)]
  · intro i hreg1 hreg2 harray hbank
    exact (fz i hreg1 hbank).trans (uf i hreg2 harray)

/-- Concrete placement of the two code blocks in an arbitrary enclosing program. -/
theorem placed_compose (pre tail : List Instr) :
    let P := pre ++ (enumCode pre.length ++
      (Stage50.Dictionary.pass (pre.length+17) ++ tail))
    EnumAt P pre.length ∧ Stage50.Dictionary.Code P (pre.length+17) := by
  dsimp only
  constructor
  · exact placedEnum pre _
  · have hlen : (enumCode pre.length).length = 17 := rfl
    have h := Stage50.Dictionary.linked (pre ++ enumCode pre.length) tail
    rw [List.length_append,hlen] at h
    simpa only [List.append_assoc] using h

/-- Drop the active-register requirements of a completed dictionary. -/
theorem bank_of_dict {D S U : Nat} {l : List Nat}
    (h : Stage50.Dictionary.Dict m D S U l) : Bank m D S U l :=
  ⟨h.safe,h.fence,h.room,h.space,h.keys,h.dense,h.index⟩

/-- An older bank survives a later composition whose array and banks begin
    after the entire older bank. This does not assume initialized inverse cells. -/
theorem preserve_earlier_bank {u : Mem w} {D1 S1 U1 : Nat} {l1 : List Nat}
    (h : Bank m D1 S1 U1 l1) (ha : S1+U1 ≤ A) (hd : A ≤ D)
    (fr : ∀ i, (i < 70 ∨ 83 < i) → (i < 103 ∨ 109 < i) →
        (i < A ∨ A+2^k ≤ i) → (i < D ∨ S+U ≤ i) → u i = m i) :
    Bank u D1 S1 U1 l1 := by
  have hs := h.safe
  have hp := h.space
  refine ⟨h.safe,?_,h.room,h.space,h.keys,?_,?_⟩
  · rw [fr 127 (by omega) (by omega) (by omega) (by omega)]
    exact h.fence
  · intro i v hv
    have hi := (List.getElem?_eq_some_iff.mp hv).choose
    rw [fr (D1+i) (by omega) (by omega) (by omega) (by omega)]
    exact h.dense i v hv
  · intro i v hv
    have hv' := h.keys i v hv
    rw [fr (S1+v) (by omega) (by omega) (by omega) (by omega)]
    exact h.index i v hv


def saveFirst : List Instr := [.add 97 72 83, .add 98 73 83, .add 99 71 83]

/-- Save the active dictionary's metadata into the registers used by lookup2. -/
theorem saveFirst_trace
    (h0 : m 83 = 0)
    (e : ∀ i, i < 3 → P.getD (p+i) .reject = saveFirst.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 3 ⟨p+3,r,u⟩ ∧
      u 97 = m 72 ∧ u 98 = m 73 ∧ u 99 = m 71 ∧
      ∀ i, i ≠ 97 → i ≠ 98 → i ≠ 99 → u i = m i := by
  have t0 := beginTrace P ρ p r m
  have t1 := add (i:=97) (a:=72) (b:=83) t0 (e 0 (by decide)) rfl (by decide) (by decide)
  have t2 := add (i:=98) (a:=73) (b:=83) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=99) (a:=71) (b:=83) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t3,?_,?_,?_,?_⟩
  · simp [wr,h0]
  · simp [wr,h0]
  · simp [wr,h0]
  · intro i h1 h2 h3
    simp [wr,h1,h2,h3]

def saveSecond : List Instr := [.add 100 72 83, .add 101 73 83, .add 102 71 83]

/-- Save the active dictionary's metadata into the registers used by lookup2. -/
theorem saveSecond_trace
    (h0 : m 83 = 0)
    (e : ∀ i, i < 3 → P.getD (p+i) .reject = saveSecond.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 3 ⟨p+3,r,u⟩ ∧
      u 100 = m 72 ∧ u 101 = m 73 ∧ u 102 = m 71 ∧
      ∀ i, i ≠ 100 → i ≠ 101 → i ≠ 102 → u i = m i := by
  have t0 := beginTrace P ρ p r m
  have t1 := add (i:=100) (a:=72) (b:=83) t0 (e 0 (by decide)) rfl (by decide) (by decide)
  have t2 := add (i:=101) (a:=73) (b:=83) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=102) (a:=71) (b:=83) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t3,?_,?_,?_,?_⟩
  · simp [wr,h0]
  · simp [wr,h0]
  · simp [wr,h0]
  · intro i h1 h2 h3
    simp [wr,h1,h2,h3]

#print axioms enum_compact_framed
#print axioms placed_compose
#print axioms bank_of_dict
#print axioms preserve_earlier_bank
#print axioms saveFirst_trace
#print axioms saveSecond_trace
end Stage51.Composition
