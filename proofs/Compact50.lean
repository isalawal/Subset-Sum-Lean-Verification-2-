import SparseSet50

namespace Stage50.Dictionary
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {w pc r D S U k : Nat} {P : List Instr}
  {m u ρ : Mem w} {l : List Nat}

/-- No other RAM words modified. -/
def Writes (m u : Mem w) (d s : Nat) : Prop :=
  ∀ i, (i < 74 ∨ 79 < i) → i ≠ 71 → i ≠ d → i ≠ s → u i = m i

theorem Dict.snoc (h : Dict m D S U l) (hk : k < U) (hn : k ∉ l) (hd : D + l.length < S)
    (hw : Writes m u (D+l.length) (S+k))
    (hu : (u 71).toNat = l.length+1)
    (hf : (u (D+l.length)).toNat = k)
    (hb : (u (S+k)).toNat = l.length) : Dict u D S U (l++[k]) := by
  have := h.safe
  have splitrow (i v : Nat) (hi : (l++[k])[i]? = some v) :
      l[i]? = some v ∨ (i = l.length ∧ v = k) := by
    by_cases hil : i < l.length
    · left; rwa [List.getElem?_append_left hil] at hi
    have ht := (List.getElem?_eq_some_iff.mp hi).choose
    simp only [List.length_append,List.length_cons,List.length_nil] at ht
    have he : i = l.length := by omega
    subst i
    right
    rw [List.getElem?_append_right (by omega),Nat.sub_self] at hi
    exact ⟨rfl,(Option.some.inj hi).symm⟩
  refine ⟨h.safe,?_,h.room,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hw _ (by omega) (by omega) (by omega) (by omega)]; exact h.fence
  · simpa using hu
  · rw [hw _ (by omega) (by omega) (by omega) (by omega)]; exact h.db
  · rw [hw _ (by omega) (by omega) (by omega) (by omega)]; exact h.sb
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · intro i v hi
    rcases splitrow i v hi with hv|⟨rfl,rfl⟩
    · exact h.keys i v hv
    · exact hk
  · intro i v hi
    rcases splitrow i v hi with hv|⟨rfl,rfl⟩
    · have := (List.getElem?_eq_some_iff.mp hv).choose
      rw [hw _ (by omega) (by omega) (by omega) (by omega)]
      exact h.dense i v hv
    · exact hf
  · intro i v hi
    rcases splitrow i v hi with hv|⟨rfl,rfl⟩
    · have hne : v ≠ k := by
        intro eq
        exact hn (eq ▸ List.mem_iff_getElem?.mpr ⟨i,hv⟩)
      rw [hw _ (by omega) (by omega) (by omega) (by omega)]
      exact h.index i v hv
    · exact hb

theorem put (h : Dict m D S U l) (hk : k < U) (hn : k ∉ l) (hd : D + l.length < S)
    (he : (m 70).toNat = k) (hp : (m 75).toNat = S+k) (ho : (m 74).toNat = 1)
    (e : At P pc) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨pc+11,r,m⟩ 4 ⟨pc+15,r,u⟩ ∧ Dict u D S U (l++[k]) ∧
      Writes m u (D+l.length) (S+k) := by
  have hw := h.room
  have hs := h.safe
  have hg := h.fence
  have ha : (m 72 + m 71).toNat = D+l.length := by
    rw [BitVec.toNat_add,h.db,h.len,Nat.mod_eq_of_lt (by omega)]
  let f := wr m 77 (m 72 + m 71)
  let g := wr f (S+k) (m 71)
  let z := wr g (D+l.length) (m 70)
  let u := wr z 71 (m 71 + m 74)
  have t0 := beginTrace P ρ (pc+11) r m
  have t1 := add (i:=77) (a:=72) (b:=71) t0 (e 11 (by decide)) rfl (by decide) (by decide)
  have t2 := store (a:=75) (b:=71) t1 (e 12 (by decide)) (by decide) (by decide)
    (show (m 127).toNat ≤ (m 75).toNat by omega) (show (m 75).toNat ≠ 8 by omega)
  change Traced P ρ ⟨pc+11,r,m⟩ 2 ⟨pc+13,r,wr f (m 75).toNat (m 71)⟩ at t2
  rw [hp] at t2
  have fg (i : Nat) (hi : i < 128) : g i = f i := by
    simp [g,wr,show i ≠ S+k by omega]
  have gi : (g 77).toNat = D+l.length := by rw [fg _ (by decide)]; exact ha
  have gc : (g 127).toNat = (m 127).toNat := by rw [fg _ (by decide)]; rfl
  have t3 := store (a:=77) (b:=70) t2 (e 13 (by decide)) (by decide) (by decide)
    (show (g 127).toNat ≤ (g 77).toNat by omega) (show (g 77).toNat ≠ 8 by omega)
  change Traced P ρ ⟨pc+11,r,m⟩ 3 ⟨pc+14,r,wr g (g 77).toNat (g 70)⟩ at t3
  rw [gi,fg _ (by decide)] at t3
  have t4 := add (i:=71) (a:=71) (b:=74) t3 (e 14 (by decide)) rfl (by decide) (by decide)
  change Traced P ρ ⟨pc+11,r,m⟩ 4 ⟨pc+15,r,wr z 71 (z 71 + z 74)⟩ at t4
  have fe (i : Nat) (hi : i < 77) : z i = m i := by
    simp [z,g,f,wr,show i ≠ 77 by omega,show i ≠ S+k by omega,show i ≠ D+l.length by omega]
  rw [fe _ (by decide),fe _ (by decide)] at t4
  have hf : Writes m u (D+l.length) (S+k) := by
    intro i hi hi' hid his
    simp [u,z,g,f,wr,hi',hid,his,show i ≠ 77 by omega]
  refine ⟨u,t4,h.snoc hk hn hd hf ?_ ?_ ?_,hf⟩
  · change (m 71+m 74).toNat = _
    rw [BitVec.toNat_add,h.len,ho,Nat.mod_eq_of_lt (by omega)]
  · simp [u,z,wr,show D+l.length ≠ 71 by omega,he]
  · simp [u,z,g,wr,show S+k ≠ 71 by omega,show S+k ≠ D+l.length by omega,h.len]

def unique (l : List Nat) (k : Nat) := if k ∈ l then l else l++[k]

theorem insert (h : Dict m D S U l) (hk : k < U) (hd : D + l.length < S)
    (he : (m 70).toNat = k) (e : At P pc) (ρ : Mem w) (r : Nat) :
    ∃ t ≤ 14, ∃ u, Traced P ρ ⟨pc,r,m⟩ t ⟨pc+15,r,u⟩ ∧ Dict u D S U (unique l k) ∧
      Writes m u (D+l.length) (S+k) := by
  obtain ⟨t,ht,v,hr,fv,hp,ho⟩ := probe h hk he e ρ r
  by_cases hs : k ∈ l
  · rw [ite_eq_left hs] at hr
    rw [unique,ite_eq_left hs]
    exact ⟨t,by omega,v,hr,h.frame fv,fun i hi _ _ _ => fv i hi⟩
  rw [ite_eq_right hs] at hr
  rw [unique,ite_eq_right hs]
  obtain ⟨u,hz,hu,hw⟩ := put (h.frame fv) hk hs hd (by rw [fv _ (by omega),he]) hp ho e ρ r
  refine ⟨t+4,by omega,u,hr.join hz,hu,?_⟩
  intro i hi h1 h2 h3
  exact (hw i hi h1 h2 h3).trans (fv i hi)

#print axioms Dict.snoc
#print axioms put
#print axioms insert
end Stage50.Dictionary
