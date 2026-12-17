import Pass50
import Stage49.bounds.proof.Reserve
namespace Stage50.Dictionary
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Bounds
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {w a pc D S U : Nat} {P : List Instr}
  {m : Mem w} {l xs : List Nat}

theorem distinct (h : l.Nodup) (xs : List Nat) : (xs.foldl unique l).Nodup := by
  induction xs generalizing l with
  | nil => exact h
  | cons k xs ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold unique
    split
    · exact h
    · rename_i hk
      rw [List.nodup_append]
      exact ⟨h,by simp,by simp; intro a ha h; exact hk (h ▸ ha)⟩

theorem member (l xs : List Nat) (v : Nat) :
    v ∈ xs.foldl unique l ↔ v ∈ l ∨ v ∈ xs := by
  induction xs generalizing l with
  | nil => simp
  | cons k xs ih =>
    rw [List.foldl_cons,ih,List.mem_cons]
    unfold unique
    split
    · rename_i hk
      constructor
      · rintro (h|h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h|rfl|h)
        · exact Or.inl h
        · exact Or.inl hk
        · exact Or.inr h
    · simp only [List.mem_append,List.mem_singleton,or_assoc]

/-- Physical compaction from arbitrary scratch. D and S are the two region
bases in registers 72 and 73, the input pointers are in 80 and 81. -/
theorem compact (e : Code P pc) (h : Read m a D U xs)
    (hg : (m 127).toNat ≤ D) (hd : (m 72).toNat = D) (hs : (m 73).toNat = S)
    (hw : S+U < 2^w) (hc : D+xs.length ≤ S) (ρ : Mem w) (r : Nat) :
    ∃ t ≤ 18*xs.length+5, ∃ z out, Traced P ρ ⟨pc,r,m⟩ t ⟨pc+23,r,z⟩ ∧
      Dict z D S U out ∧ Untouched D S U m z ∧
      out.Nodup ∧ ∀ v, v ∈ out ↔ v ∈ xs := by
  have ha := h.lo
  have hb := h.hi
  let u := wr (wr (wr m 82 1) 83 0) 71 0
  have hu (i : Nat) (hi : i ≠ 71) (hz : i ≠ 83) (ho : i ≠ 82) : u i = m i := by
    simp [u,wr,hi,hz,ho]
  have hw0 : 0 < w := by
    apply Nat.lt_of_not_ge; intro hz; rw [show w=0 by omega,Nat.pow_zero] at hw; omega
  have t0 := beginTrace P ρ pc r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := sub (i:=83) (a:=82) (b:=82) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := sub (i:=71) (a:=82) (b:=82) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  change Traced P ρ ⟨pc,r,m⟩ 3 ⟨pc+3,r,wr (wr (wr m 82 1) 83 (1-1)) 71 (1-1)⟩ at t3
  rw [BitVec.sub_self] at t3
  have hst : State u a D S U [] xs := by
    refine ⟨⟨by omega,hg,hw,rfl,hd,hs,by simpa using Nat.le_trans (Nat.le_add_right _ _) hc,
      ?_,?_,?_⟩,hc,⟨ha,hb,h.start,h.finish,?_,h.small⟩,rfl,?_⟩
    · simp
    · simp
    · simp
    · intro i v hv
      rw [hu _ (by omega) (by omega) (by omega)]
      exact h.mem i v hv
    · exact BitVec.toNat_one (by omega)
  obtain ⟨t,ht,z,tz,hz,fz⟩ := scan hst e ρ r
  refine ⟨3+t,by omega,z,_,t3.join tz,hz,?_,distinct (by simp) xs,?_⟩
  · intro i hi hr
    rw [fz _ hi hr,hu _ (by omega) (by omega) (by omega)]
  · intro v; simp only [member,List.not_mem_nil,false_or]

/-- A separate high-address reservation. The large inverse bank is virtual,
with only one reachable modified slot per distinct accepted visit. -/
def bank (n : Nat) := 2^(4*n)

theorem layout (n b : Nat) (hn : 3 ≤ n) (hb : 1 ≤ b) :
    firstFree n + ticks n + ticks n ≤ bank n ∧
    bank n + ticks n ≤ 2*bank n ∧
    2*bank n + bank n < 2^wordLength n b := by
  have hs : 2^(n+8) ≤ bank n := Nat.pow_le_pow_right (by decide : 0<2) (by omega : n+8 ≤ 4*n)
  rw [Nat.pow_add,show 2^8=256 by decide] at hs
  have hn' := stage_n_le_pow n
  have ht : ticks n ≤ 2^n := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have hw : 2^(4*n+2) ≤ 2^wordLength n b :=
    Nat.pow_le_pow_right (by decide : 0<2) (by unfold wordLength; omega)
  rw [Nat.pow_add,show 2^2=4 by decide] at hw
  change bank n*4 ≤ _ at hw
  unfold firstFree
  omega

#print axioms distinct
#print axioms member
#print axioms compact
#print axioms layout
end Stage50.Dictionary
