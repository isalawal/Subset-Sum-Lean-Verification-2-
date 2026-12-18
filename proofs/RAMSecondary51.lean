import CanonicalRisk51
import PhysicalTape51
import AliasPrimary51

/-! RAM continuation: exact secondary-prime setup and one successful draw.
The code is the existing literal 105-instruction block, unchanged.
Fuel remains an explicit precondition; the outer bank/cap proof must establish it.
This module does not prove the complete alias branch. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage49.Randomness
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def secondaryDebit51 (n : Nat) : Nat :=
  1+n^3*(1+rootCap (secondary n))

/-- Abstract a single concrete memory write before the next instruction is elaborated. -/
private theorem secondaryCommit51 {w j pc r i : Nat} {P : List Instr}
    {ρ m : Mem w} {s : Config w} {v : BitVec w}
    (h : Traced P ρ s j ⟨pc,r,wr m i v⟩) :
    ∃ u, Traced P ρ s j ⟨pc,r,u⟩ ∧ u i = v ∧
      (∀ k : Nat, (k ≠ i) → u k = m k) := by
  refine ⟨wr m i v,h,?_,?_⟩
  · simp [wr]
  · intro k hk; simp [wr,hk]

private theorem secondaryBlock0to851 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (hw : 0 < wordLength n b)
    (constantRoom : 10000000 < 2^wordLength n b)
    (in82 : (m 82).toNat = 1)
    (e : ∀ i, (i < 86) → P.getD (p+i) .reject = (secondarySetup51 p).getD i .reject) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+0,r,m⟩ 8 ⟨p+8,r,u⟩ ∧
      (u 45).toNat = 68 ∧
      (∀ k : Nat, (k ≠ 45) → u k = m k) := by
  have t0 := beginTrace P ρ (p+0) r m
  obtain ⟨u1,t1,write1,f1⟩ := secondaryCommit51 (one (i:=45) t0 (e 0 (by decide)) rfl)
  have val1 : (u1 45).toNat = 1 := by
    rw [write1]
    exact BitVec.toNat_one hw
  obtain ⟨u2,t2,write2,f2⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t1 (e 1 (by decide)) rfl (by decide) (by decide))
  have val2 : (u2 45).toNat = 2 := by
    rw [write2]
    exact alloc_add_exact val1 val1 (Nat.lt_of_le_of_lt (by decide : 1+1 ≤ 10000000) constantRoom)
  obtain ⟨u3,t3,write3,f3⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t2 (e 2 (by decide)) rfl (by decide) (by decide))
  have val3 : (u3 45).toNat = 4 := by
    rw [write3]
    exact alloc_add_exact val2 val2 (Nat.lt_of_le_of_lt (by decide : 2+2 ≤ 10000000) constantRoom)
  obtain ⟨u4,t4,write4,f4⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t3 (e 3 (by decide)) rfl (by decide) (by decide))
  have val4 : (u4 45).toNat = 8 := by
    rw [write4]
    exact alloc_add_exact val3 val3 (Nat.lt_of_le_of_lt (by decide : 4+4 ≤ 10000000) constantRoom)
  obtain ⟨u5,t5,write5,f5⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t4 (e 4 (by decide)) rfl (by decide) (by decide))
  have val5 : (u5 45).toNat = 16 := by
    rw [write5]
    exact alloc_add_exact val4 val4 (Nat.lt_of_le_of_lt (by decide : 8+8 ≤ 10000000) constantRoom)
  have r5a82 : (u5 82).toNat = 1 := by
    rw [f5 82 (by decide), f4 82 (by decide), f3 82 (by decide), f2 82 (by decide), f1 82 (by decide)]
    exact in82
  obtain ⟨u6,t6,write6,f6⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=82) t5 (e 5 (by decide)) rfl (by decide) (by decide))
  have val6 : (u6 45).toNat = 17 := by
    rw [write6]
    exact alloc_add_exact val5 r5a82 (Nat.lt_of_le_of_lt (by decide : 16+1 ≤ 10000000) constantRoom)
  obtain ⟨u7,t7,write7,f7⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t6 (e 6 (by decide)) rfl (by decide) (by decide))
  have val7 : (u7 45).toNat = 34 := by
    rw [write7]
    exact alloc_add_exact val6 val6 (Nat.lt_of_le_of_lt (by decide : 17+17 ≤ 10000000) constantRoom)
  obtain ⟨u8,t8,write8,f8⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t7 (e 7 (by decide)) rfl (by decide) (by decide))
  have val8 : (u8 45).toNat = 68 := by
    rw [write8]
    exact alloc_add_exact val7 val7 (Nat.lt_of_le_of_lt (by decide : 34+34 ≤ 10000000) constantRoom)
  refine ⟨u8,t8,val8,?_⟩
  intro k h45
  exact (f8 k h45).trans ((f7 k h45).trans ((f6 k h45).trans ((f5 k h45).trans ((f4 k h45).trans ((f3 k h45).trans ((f2 k h45).trans (f1 k h45)))))))

#print axioms secondaryBlock0to851

private theorem secondaryBlock8to1651 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (constantRoom : 10000000 < 2^wordLength n b)
    (in45 : (m 45).toNat = 68)
    (in82 : (m 82).toNat = 1)
    (e : ∀ i, (i < 86) → P.getD (p+i) .reject = (secondarySetup51 p).getD i .reject) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+8,r,m⟩ 8 ⟨p+16,r,u⟩ ∧
      (u 45).toNat = 1117 ∧
      (∀ k : Nat, (k ≠ 45) → u k = m k) := by
  have t8 := beginTrace P ρ (p+8) r m
  obtain ⟨u9,t9,write9,f9⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=82) t8 (e 8 (by decide)) rfl (by decide) (by decide))
  have val9 : (u9 45).toNat = 69 := by
    rw [write9]
    exact alloc_add_exact in45 in82 (Nat.lt_of_le_of_lt (by decide : 68+1 ≤ 10000000) constantRoom)
  obtain ⟨u10,t10,write10,f10⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t9 (e 9 (by decide)) rfl (by decide) (by decide))
  have val10 : (u10 45).toNat = 138 := by
    rw [write10]
    exact alloc_add_exact val9 val9 (Nat.lt_of_le_of_lt (by decide : 69+69 ≤ 10000000) constantRoom)
  have r10a82 : (u10 82).toNat = 1 := by
    rw [f10 82 (by decide), f9 82 (by decide)]
    exact in82
  obtain ⟨u11,t11,write11,f11⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=82) t10 (e 10 (by decide)) rfl (by decide) (by decide))
  have val11 : (u11 45).toNat = 139 := by
    rw [write11]
    exact alloc_add_exact val10 r10a82 (Nat.lt_of_le_of_lt (by decide : 138+1 ≤ 10000000) constantRoom)
  obtain ⟨u12,t12,write12,f12⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t11 (e 11 (by decide)) rfl (by decide) (by decide))
  have val12 : (u12 45).toNat = 278 := by
    rw [write12]
    exact alloc_add_exact val11 val11 (Nat.lt_of_le_of_lt (by decide : 139+139 ≤ 10000000) constantRoom)
  have r12a82 : (u12 82).toNat = 1 := by
    rw [f12 82 (by decide), f11 82 (by decide)]
    exact r10a82
  obtain ⟨u13,t13,write13,f13⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=82) t12 (e 12 (by decide)) rfl (by decide) (by decide))
  have val13 : (u13 45).toNat = 279 := by
    rw [write13]
    exact alloc_add_exact val12 r12a82 (Nat.lt_of_le_of_lt (by decide : 278+1 ≤ 10000000) constantRoom)
  obtain ⟨u14,t14,write14,f14⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t13 (e 13 (by decide)) rfl (by decide) (by decide))
  have val14 : (u14 45).toNat = 558 := by
    rw [write14]
    exact alloc_add_exact val13 val13 (Nat.lt_of_le_of_lt (by decide : 279+279 ≤ 10000000) constantRoom)
  obtain ⟨u15,t15,write15,f15⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t14 (e 14 (by decide)) rfl (by decide) (by decide))
  have val15 : (u15 45).toNat = 1116 := by
    rw [write15]
    exact alloc_add_exact val14 val14 (Nat.lt_of_le_of_lt (by decide : 558+558 ≤ 10000000) constantRoom)
  have r15a82 : (u15 82).toNat = 1 := by
    rw [f15 82 (by decide), f14 82 (by decide), f13 82 (by decide)]
    exact r12a82
  obtain ⟨u16,t16,write16,f16⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=82) t15 (e 15 (by decide)) rfl (by decide) (by decide))
  have val16 : (u16 45).toNat = 1117 := by
    rw [write16]
    exact alloc_add_exact val15 r15a82 (Nat.lt_of_le_of_lt (by decide : 1116+1 ≤ 10000000) constantRoom)
  refine ⟨u16,t16,val16,?_⟩
  intro k h45
  exact (f16 k h45).trans ((f15 k h45).trans ((f14 k h45).trans ((f13 k h45).trans ((f12 k h45).trans ((f11 k h45).trans ((f10 k h45).trans (f9 k h45)))))))

#print axioms secondaryBlock8to1651

private theorem secondaryBlock16to2451 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (constantRoom : 10000000 < 2^wordLength n b)
    (in45 : (m 45).toNat = 1117)
    (in82 : (m 82).toNat = 1)
    (e : ∀ i, (i < 86) → P.getD (p+i) .reject = (secondarySetup51 p).getD i .reject) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+16,r,m⟩ 8 ⟨p+24,r,u⟩ ∧
      (u 45).toNat = 17887 ∧
      (∀ k : Nat, (k ≠ 45) → u k = m k) := by
  have t16 := beginTrace P ρ (p+16) r m
  obtain ⟨u17,t17,write17,f17⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t16 (e 16 (by decide)) rfl (by decide) (by decide))
  have val17 : (u17 45).toNat = 2234 := by
    rw [write17]
    exact alloc_add_exact in45 in45 (Nat.lt_of_le_of_lt (by decide : 1117+1117 ≤ 10000000) constantRoom)
  have r17a82 : (u17 82).toNat = 1 := by
    rw [f17 82 (by decide)]
    exact in82
  obtain ⟨u18,t18,write18,f18⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=82) t17 (e 17 (by decide)) rfl (by decide) (by decide))
  have val18 : (u18 45).toNat = 2235 := by
    rw [write18]
    exact alloc_add_exact val17 r17a82 (Nat.lt_of_le_of_lt (by decide : 2234+1 ≤ 10000000) constantRoom)
  obtain ⟨u19,t19,write19,f19⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t18 (e 18 (by decide)) rfl (by decide) (by decide))
  have val19 : (u19 45).toNat = 4470 := by
    rw [write19]
    exact alloc_add_exact val18 val18 (Nat.lt_of_le_of_lt (by decide : 2235+2235 ≤ 10000000) constantRoom)
  have r19a82 : (u19 82).toNat = 1 := by
    rw [f19 82 (by decide), f18 82 (by decide)]
    exact r17a82
  obtain ⟨u20,t20,write20,f20⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=82) t19 (e 19 (by decide)) rfl (by decide) (by decide))
  have val20 : (u20 45).toNat = 4471 := by
    rw [write20]
    exact alloc_add_exact val19 r19a82 (Nat.lt_of_le_of_lt (by decide : 4470+1 ≤ 10000000) constantRoom)
  obtain ⟨u21,t21,write21,f21⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t20 (e 20 (by decide)) rfl (by decide) (by decide))
  have val21 : (u21 45).toNat = 8942 := by
    rw [write21]
    exact alloc_add_exact val20 val20 (Nat.lt_of_le_of_lt (by decide : 4471+4471 ≤ 10000000) constantRoom)
  have r21a82 : (u21 82).toNat = 1 := by
    rw [f21 82 (by decide), f20 82 (by decide)]
    exact r19a82
  obtain ⟨u22,t22,write22,f22⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=82) t21 (e 21 (by decide)) rfl (by decide) (by decide))
  have val22 : (u22 45).toNat = 8943 := by
    rw [write22]
    exact alloc_add_exact val21 r21a82 (Nat.lt_of_le_of_lt (by decide : 8942+1 ≤ 10000000) constantRoom)
  obtain ⟨u23,t23,write23,f23⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t22 (e 22 (by decide)) rfl (by decide) (by decide))
  have val23 : (u23 45).toNat = 17886 := by
    rw [write23]
    exact alloc_add_exact val22 val22 (Nat.lt_of_le_of_lt (by decide : 8943+8943 ≤ 10000000) constantRoom)
  have r23a82 : (u23 82).toNat = 1 := by
    rw [f23 82 (by decide), f22 82 (by decide)]
    exact r21a82
  obtain ⟨u24,t24,write24,f24⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=82) t23 (e 23 (by decide)) rfl (by decide) (by decide))
  have val24 : (u24 45).toNat = 17887 := by
    rw [write24]
    exact alloc_add_exact val23 r23a82 (Nat.lt_of_le_of_lt (by decide : 17886+1 ≤ 10000000) constantRoom)
  refine ⟨u24,t24,val24,?_⟩
  intro k h45
  exact (f24 k h45).trans ((f23 k h45).trans ((f22 k h45).trans ((f21 k h45).trans ((f20 k h45).trans ((f19 k h45).trans ((f18 k h45).trans (f17 k h45)))))))

#print axioms secondaryBlock16to2451

private theorem secondaryBlock24to3051 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (constantRoom : 10000000 < 2^wordLength n b)
    (in45 : (m 45).toNat = 17887)
    (in82 : (m 82).toNat = 1)
    (e : ∀ i, (i < 86) → P.getD (p+i) .reject = (secondarySetup51 p).getD i .reject) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+24,r,m⟩ 6 ⟨p+30,r,u⟩ ∧
      (u 45).toNat = 286202 ∧
      (∀ k : Nat, (k ≠ 45) → u k = m k) := by
  have t24 := beginTrace P ρ (p+24) r m
  obtain ⟨u25,t25,write25,f25⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t24 (e 24 (by decide)) rfl (by decide) (by decide))
  have val25 : (u25 45).toNat = 35774 := by
    rw [write25]
    exact alloc_add_exact in45 in45 (Nat.lt_of_le_of_lt (by decide : 17887+17887 ≤ 10000000) constantRoom)
  have r25a82 : (u25 82).toNat = 1 := by
    rw [f25 82 (by decide)]
    exact in82
  obtain ⟨u26,t26,write26,f26⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=82) t25 (e 25 (by decide)) rfl (by decide) (by decide))
  have val26 : (u26 45).toNat = 35775 := by
    rw [write26]
    exact alloc_add_exact val25 r25a82 (Nat.lt_of_le_of_lt (by decide : 35774+1 ≤ 10000000) constantRoom)
  obtain ⟨u27,t27,write27,f27⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t26 (e 26 (by decide)) rfl (by decide) (by decide))
  have val27 : (u27 45).toNat = 71550 := by
    rw [write27]
    exact alloc_add_exact val26 val26 (Nat.lt_of_le_of_lt (by decide : 35775+35775 ≤ 10000000) constantRoom)
  obtain ⟨u28,t28,write28,f28⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t27 (e 27 (by decide)) rfl (by decide) (by decide))
  have val28 : (u28 45).toNat = 143100 := by
    rw [write28]
    exact alloc_add_exact val27 val27 (Nat.lt_of_le_of_lt (by decide : 71550+71550 ≤ 10000000) constantRoom)
  have r28a82 : (u28 82).toNat = 1 := by
    rw [f28 82 (by decide), f27 82 (by decide), f26 82 (by decide)]
    exact r25a82
  obtain ⟨u29,t29,write29,f29⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=82) t28 (e 28 (by decide)) rfl (by decide) (by decide))
  have val29 : (u29 45).toNat = 143101 := by
    rw [write29]
    exact alloc_add_exact val28 r28a82 (Nat.lt_of_le_of_lt (by decide : 143100+1 ≤ 10000000) constantRoom)
  obtain ⟨u30,t30,write30,f30⟩ := secondaryCommit51 (add (i:=45) (a:=45) (b:=45) t29 (e 29 (by decide)) rfl (by decide) (by decide))
  have val30 : (u30 45).toNat = 286202 := by
    rw [write30]
    exact alloc_add_exact val29 val29 (Nat.lt_of_le_of_lt (by decide : 143101+143101 ≤ 10000000) constantRoom)
  refine ⟨u30,t30,val30,?_⟩
  intro k h45
  exact (f30 k h45).trans ((f29 k h45).trans ((f28 k h45).trans ((f27 k h45).trans ((f26 k h45).trans (f25 k h45)))))

#print axioms secondaryBlock24to3051

private theorem secondaryBlock30to3851 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (hw : 0 < wordLength n b)
    (constantRoom : 10000000 < 2^wordLength n b)
    (in82 : (m 82).toNat = 1)
    (e : ∀ i, (i < 86) → P.getD (p+i) .reject = (secondarySetup51 p).getD i .reject) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+30,r,m⟩ 8 ⟨p+38,r,u⟩ ∧
      (u 46).toNat = 38 ∧
      (∀ k : Nat, (k ≠ 46) → u k = m k) := by
  have t30 := beginTrace P ρ (p+30) r m
  obtain ⟨u31,t31,write31,f31⟩ := secondaryCommit51 (one (i:=46) t30 (e 30 (by decide)) rfl)
  have val31 : (u31 46).toNat = 1 := by
    rw [write31]
    exact BitVec.toNat_one hw
  obtain ⟨u32,t32,write32,f32⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t31 (e 31 (by decide)) rfl (by decide) (by decide))
  have val32 : (u32 46).toNat = 2 := by
    rw [write32]
    exact alloc_add_exact val31 val31 (Nat.lt_of_le_of_lt (by decide : 1+1 ≤ 10000000) constantRoom)
  obtain ⟨u33,t33,write33,f33⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t32 (e 32 (by decide)) rfl (by decide) (by decide))
  have val33 : (u33 46).toNat = 4 := by
    rw [write33]
    exact alloc_add_exact val32 val32 (Nat.lt_of_le_of_lt (by decide : 2+2 ≤ 10000000) constantRoom)
  obtain ⟨u34,t34,write34,f34⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t33 (e 33 (by decide)) rfl (by decide) (by decide))
  have val34 : (u34 46).toNat = 8 := by
    rw [write34]
    exact alloc_add_exact val33 val33 (Nat.lt_of_le_of_lt (by decide : 4+4 ≤ 10000000) constantRoom)
  have r34a82 : (u34 82).toNat = 1 := by
    rw [f34 82 (by decide), f33 82 (by decide), f32 82 (by decide), f31 82 (by decide)]
    exact in82
  obtain ⟨u35,t35,write35,f35⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=82) t34 (e 34 (by decide)) rfl (by decide) (by decide))
  have val35 : (u35 46).toNat = 9 := by
    rw [write35]
    exact alloc_add_exact val34 r34a82 (Nat.lt_of_le_of_lt (by decide : 8+1 ≤ 10000000) constantRoom)
  obtain ⟨u36,t36,write36,f36⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t35 (e 35 (by decide)) rfl (by decide) (by decide))
  have val36 : (u36 46).toNat = 18 := by
    rw [write36]
    exact alloc_add_exact val35 val35 (Nat.lt_of_le_of_lt (by decide : 9+9 ≤ 10000000) constantRoom)
  have r36a82 : (u36 82).toNat = 1 := by
    rw [f36 82 (by decide), f35 82 (by decide)]
    exact r34a82
  obtain ⟨u37,t37,write37,f37⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=82) t36 (e 36 (by decide)) rfl (by decide) (by decide))
  have val37 : (u37 46).toNat = 19 := by
    rw [write37]
    exact alloc_add_exact val36 r36a82 (Nat.lt_of_le_of_lt (by decide : 18+1 ≤ 10000000) constantRoom)
  obtain ⟨u38,t38,write38,f38⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t37 (e 37 (by decide)) rfl (by decide) (by decide))
  have val38 : (u38 46).toNat = 38 := by
    rw [write38]
    exact alloc_add_exact val37 val37 (Nat.lt_of_le_of_lt (by decide : 19+19 ≤ 10000000) constantRoom)
  refine ⟨u38,t38,val38,?_⟩
  intro k h46
  exact (f38 k h46).trans ((f37 k h46).trans ((f36 k h46).trans ((f35 k h46).trans ((f34 k h46).trans ((f33 k h46).trans ((f32 k h46).trans (f31 k h46)))))))

#print axioms secondaryBlock30to3851

private theorem secondaryBlock38to4651 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (constantRoom : 10000000 < 2^wordLength n b)
    (in46 : (m 46).toNat = 38)
    (in82 : (m 82).toNat = 1)
    (e : ∀ i, (i < 86) → P.getD (p+i) .reject = (secondarySetup51 p).getD i .reject) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+38,r,m⟩ 8 ⟨p+46,r,u⟩ ∧
      (u 46).toNat = 2441 ∧
      (∀ k : Nat, (k ≠ 46) → u k = m k) := by
  have t38 := beginTrace P ρ (p+38) r m
  obtain ⟨u39,t39,write39,f39⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t38 (e 38 (by decide)) rfl (by decide) (by decide))
  have val39 : (u39 46).toNat = 76 := by
    rw [write39]
    exact alloc_add_exact in46 in46 (Nat.lt_of_le_of_lt (by decide : 38+38 ≤ 10000000) constantRoom)
  obtain ⟨u40,t40,write40,f40⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t39 (e 39 (by decide)) rfl (by decide) (by decide))
  have val40 : (u40 46).toNat = 152 := by
    rw [write40]
    exact alloc_add_exact val39 val39 (Nat.lt_of_le_of_lt (by decide : 76+76 ≤ 10000000) constantRoom)
  obtain ⟨u41,t41,write41,f41⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t40 (e 40 (by decide)) rfl (by decide) (by decide))
  have val41 : (u41 46).toNat = 304 := by
    rw [write41]
    exact alloc_add_exact val40 val40 (Nat.lt_of_le_of_lt (by decide : 152+152 ≤ 10000000) constantRoom)
  have r41a82 : (u41 82).toNat = 1 := by
    rw [f41 82 (by decide), f40 82 (by decide), f39 82 (by decide)]
    exact in82
  obtain ⟨u42,t42,write42,f42⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=82) t41 (e 41 (by decide)) rfl (by decide) (by decide))
  have val42 : (u42 46).toNat = 305 := by
    rw [write42]
    exact alloc_add_exact val41 r41a82 (Nat.lt_of_le_of_lt (by decide : 304+1 ≤ 10000000) constantRoom)
  obtain ⟨u43,t43,write43,f43⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t42 (e 42 (by decide)) rfl (by decide) (by decide))
  have val43 : (u43 46).toNat = 610 := by
    rw [write43]
    exact alloc_add_exact val42 val42 (Nat.lt_of_le_of_lt (by decide : 305+305 ≤ 10000000) constantRoom)
  obtain ⟨u44,t44,write44,f44⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t43 (e 43 (by decide)) rfl (by decide) (by decide))
  have val44 : (u44 46).toNat = 1220 := by
    rw [write44]
    exact alloc_add_exact val43 val43 (Nat.lt_of_le_of_lt (by decide : 610+610 ≤ 10000000) constantRoom)
  obtain ⟨u45,t45,write45,f45⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t44 (e 44 (by decide)) rfl (by decide) (by decide))
  have val45 : (u45 46).toNat = 2440 := by
    rw [write45]
    exact alloc_add_exact val44 val44 (Nat.lt_of_le_of_lt (by decide : 1220+1220 ≤ 10000000) constantRoom)
  have r45a82 : (u45 82).toNat = 1 := by
    rw [f45 82 (by decide), f44 82 (by decide), f43 82 (by decide), f42 82 (by decide)]
    exact r41a82
  obtain ⟨u46,t46,write46,f46⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=82) t45 (e 45 (by decide)) rfl (by decide) (by decide))
  have val46 : (u46 46).toNat = 2441 := by
    rw [write46]
    exact alloc_add_exact val45 r45a82 (Nat.lt_of_le_of_lt (by decide : 2440+1 ≤ 10000000) constantRoom)
  refine ⟨u46,t46,val46,?_⟩
  intro k h46
  exact (f46 k h46).trans ((f45 k h46).trans ((f44 k h46).trans ((f43 k h46).trans ((f42 k h46).trans ((f41 k h46).trans ((f40 k h46).trans (f39 k h46)))))))

#print axioms secondaryBlock38to4651

private theorem secondaryBlock46to5451 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (constantRoom : 10000000 < 2^wordLength n b)
    (in46 : (m 46).toNat = 2441)
    (in82 : (m 82).toNat = 1)
    (e : ∀ i, (i < 86) → P.getD (p+i) .reject = (secondarySetup51 p).getD i .reject) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+46,r,m⟩ 8 ⟨p+54,r,u⟩ ∧
      (u 46).toNat = 78125 ∧
      (∀ k : Nat, (k ≠ 46) → u k = m k) := by
  have t46 := beginTrace P ρ (p+46) r m
  obtain ⟨u47,t47,write47,f47⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t46 (e 46 (by decide)) rfl (by decide) (by decide))
  have val47 : (u47 46).toNat = 4882 := by
    rw [write47]
    exact alloc_add_exact in46 in46 (Nat.lt_of_le_of_lt (by decide : 2441+2441 ≤ 10000000) constantRoom)
  obtain ⟨u48,t48,write48,f48⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t47 (e 47 (by decide)) rfl (by decide) (by decide))
  have val48 : (u48 46).toNat = 9764 := by
    rw [write48]
    exact alloc_add_exact val47 val47 (Nat.lt_of_le_of_lt (by decide : 4882+4882 ≤ 10000000) constantRoom)
  have r48a82 : (u48 82).toNat = 1 := by
    rw [f48 82 (by decide), f47 82 (by decide)]
    exact in82
  obtain ⟨u49,t49,write49,f49⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=82) t48 (e 48 (by decide)) rfl (by decide) (by decide))
  have val49 : (u49 46).toNat = 9765 := by
    rw [write49]
    exact alloc_add_exact val48 r48a82 (Nat.lt_of_le_of_lt (by decide : 9764+1 ≤ 10000000) constantRoom)
  obtain ⟨u50,t50,write50,f50⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t49 (e 49 (by decide)) rfl (by decide) (by decide))
  have val50 : (u50 46).toNat = 19530 := by
    rw [write50]
    exact alloc_add_exact val49 val49 (Nat.lt_of_le_of_lt (by decide : 9765+9765 ≤ 10000000) constantRoom)
  have r50a82 : (u50 82).toNat = 1 := by
    rw [f50 82 (by decide), f49 82 (by decide)]
    exact r48a82
  obtain ⟨u51,t51,write51,f51⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=82) t50 (e 50 (by decide)) rfl (by decide) (by decide))
  have val51 : (u51 46).toNat = 19531 := by
    rw [write51]
    exact alloc_add_exact val50 r50a82 (Nat.lt_of_le_of_lt (by decide : 19530+1 ≤ 10000000) constantRoom)
  obtain ⟨u52,t52,write52,f52⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t51 (e 51 (by decide)) rfl (by decide) (by decide))
  have val52 : (u52 46).toNat = 39062 := by
    rw [write52]
    exact alloc_add_exact val51 val51 (Nat.lt_of_le_of_lt (by decide : 19531+19531 ≤ 10000000) constantRoom)
  obtain ⟨u53,t53,write53,f53⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t52 (e 52 (by decide)) rfl (by decide) (by decide))
  have val53 : (u53 46).toNat = 78124 := by
    rw [write53]
    exact alloc_add_exact val52 val52 (Nat.lt_of_le_of_lt (by decide : 39062+39062 ≤ 10000000) constantRoom)
  have r53a82 : (u53 82).toNat = 1 := by
    rw [f53 82 (by decide), f52 82 (by decide), f51 82 (by decide)]
    exact r50a82
  obtain ⟨u54,t54,write54,f54⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=82) t53 (e 53 (by decide)) rfl (by decide) (by decide))
  have val54 : (u54 46).toNat = 78125 := by
    rw [write54]
    exact alloc_add_exact val53 r53a82 (Nat.lt_of_le_of_lt (by decide : 78124+1 ≤ 10000000) constantRoom)
  refine ⟨u54,t54,val54,?_⟩
  intro k h46
  exact (f54 k h46).trans ((f53 k h46).trans ((f52 k h46).trans ((f51 k h46).trans ((f50 k h46).trans ((f49 k h46).trans ((f48 k h46).trans (f47 k h46)))))))

#print axioms secondaryBlock46to5451

private theorem secondaryBlock54to6151 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (constantRoom : 10000000 < 2^wordLength n b)
    (in46 : (m 46).toNat = 78125)
    (e : ∀ i, (i < 86) → P.getD (p+i) .reject = (secondarySetup51 p).getD i .reject) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+54,r,m⟩ 7 ⟨p+61,r,u⟩ ∧
      (u 46).toNat = 10000000 ∧
      (∀ k : Nat, (k ≠ 46) → u k = m k) := by
  have t54 := beginTrace P ρ (p+54) r m
  obtain ⟨u55,t55,write55,f55⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t54 (e 54 (by decide)) rfl (by decide) (by decide))
  have val55 : (u55 46).toNat = 156250 := by
    rw [write55]
    exact alloc_add_exact in46 in46 (Nat.lt_of_le_of_lt (by decide : 78125+78125 ≤ 10000000) constantRoom)
  obtain ⟨u56,t56,write56,f56⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t55 (e 55 (by decide)) rfl (by decide) (by decide))
  have val56 : (u56 46).toNat = 312500 := by
    rw [write56]
    exact alloc_add_exact val55 val55 (Nat.lt_of_le_of_lt (by decide : 156250+156250 ≤ 10000000) constantRoom)
  obtain ⟨u57,t57,write57,f57⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t56 (e 56 (by decide)) rfl (by decide) (by decide))
  have val57 : (u57 46).toNat = 625000 := by
    rw [write57]
    exact alloc_add_exact val56 val56 (Nat.lt_of_le_of_lt (by decide : 312500+312500 ≤ 10000000) constantRoom)
  obtain ⟨u58,t58,write58,f58⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t57 (e 57 (by decide)) rfl (by decide) (by decide))
  have val58 : (u58 46).toNat = 1250000 := by
    rw [write58]
    exact alloc_add_exact val57 val57 (Nat.lt_of_le_of_lt (by decide : 625000+625000 ≤ 10000000) constantRoom)
  obtain ⟨u59,t59,write59,f59⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t58 (e 58 (by decide)) rfl (by decide) (by decide))
  have val59 : (u59 46).toNat = 2500000 := by
    rw [write59]
    exact alloc_add_exact val58 val58 (Nat.lt_of_le_of_lt (by decide : 1250000+1250000 ≤ 10000000) constantRoom)
  obtain ⟨u60,t60,write60,f60⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t59 (e 59 (by decide)) rfl (by decide) (by decide))
  have val60 : (u60 46).toNat = 5000000 := by
    rw [write60]
    exact alloc_add_exact val59 val59 (Nat.lt_of_le_of_lt (by decide : 2500000+2500000 ≤ 10000000) constantRoom)
  obtain ⟨u61,t61,write61,f61⟩ := secondaryCommit51 (add (i:=46) (a:=46) (b:=46) t60 (e 60 (by decide)) rfl (by decide) (by decide))
  have val61 : (u61 46).toNat = 10000000 := by
    rw [write61]
    exact alloc_add_exact val60 val60 (Nat.lt_of_le_of_lt (by decide : 5000000+5000000 ≤ 10000000) constantRoom)
  refine ⟨u61,t61,val61,?_⟩
  intro k h46
  exact (f61 k h46).trans ((f60 k h46).trans ((f59 k h46).trans ((f58 k h46).trans ((f57 k h46).trans ((f56 k h46).trans (f55 k h46))))))

#print axioms secondaryBlock54to6151

private theorem secondaryBlock61to6751 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (constantRoom : 10000000 < 2^wordLength n b)
    (multiplyRoom : 286202*n < 2^wordLength n b)
    (primeWordRoom : 2^(secondary n) < 2^wordLength n b)
    (quadRoom : n*n < 2^wordLength n b)
    (in45 : (m 45).toNat = 286202)
    (in46 : (m 46).toNat = 10000000)
    (in82 : (m 82).toNat = 1)
    (in126 : (m 126).toNat = n)
    (e : ∀ i, (i < 86) → P.getD (p+i) .reject = (secondarySetup51 p).getD i .reject) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+61,r,m⟩ 6 ⟨p+67,r,u⟩ ∧
      (u 0).toNat = 2^(secondary n) ∧
      (u 45).toNat = (secondary n) ∧
      (u 46).toNat = n*n ∧
      (u 47).toNat = 3 ∧
      (∀ k : Nat, (k ≠ 0) → (k ≠ 45) → (k ≠ 46) → (k ≠ 47) → u k = m k) := by
  have t61 := beginTrace P ρ (p+61) r m
  obtain ⟨u62,t62,write62,f62⟩ := secondaryCommit51 (mul (i:=45) (a:=45) (b:=126) t61 (e 61 (by decide)) rfl (by decide) (by decide))
  have val62 : (u62 45).toNat = 286202*n := by
    rw [write62]
    exact route_mul_exact in45 in126 multiplyRoom
  have r62a46 : (u62 46).toNat = 10000000 := by
    rw [f62 46 (by decide)]
    exact in46
  obtain ⟨u63,t63,write63,f63⟩ := secondaryCommit51 (prep_div (i:=45) (a:=45) (b:=46) t62 (e 62 (by decide)) rfl (by decide) (by decide))
  have val63 : (u63 45).toNat = (secondary n) := by
    rw [write63]
    exact route_div_exact val62 r62a46
  have r63a82 : (u63 82).toNat = 1 := by
    rw [f63 82 (by decide), f62 82 (by decide)]
    exact in82
  obtain ⟨u64,t64,write64,f64⟩ := secondaryCommit51 (alloc_shl (i:=0) (a:=82) (b:=45) t63 (e 63 (by decide)) rfl (by decide) (by decide))
  have val64 : (u64 0).toNat = 2^(secondary n) := by
    rw [write64]
    simpa only [Nat.one_mul] using route_shift_exact r63a82 val63 (by simpa only [Nat.one_mul] using primeWordRoom)
  have r64a126 : (u64 126).toNat = n := by
    rw [f64 126 (by decide), f63 126 (by decide), f62 126 (by decide)]
    exact in126
  obtain ⟨u65,t65,write65,f65⟩ := secondaryCommit51 (mul (i:=46) (a:=126) (b:=126) t64 (e 64 (by decide)) rfl (by decide) (by decide))
  have val65 : (u65 46).toNat = n*n := by
    rw [write65]
    exact route_mul_exact r64a126 r64a126 quadRoom
  have r65a82 : (u65 82).toNat = 1 := by
    rw [f65 82 (by decide), f64 82 (by decide)]
    exact r63a82
  obtain ⟨u66,t66,write66,f66⟩ := secondaryCommit51 (add (i:=47) (a:=82) (b:=82) t65 (e 65 (by decide)) rfl (by decide) (by decide))
  have val66 : (u66 47).toNat = 2 := by
    rw [write66]
    exact alloc_add_exact r65a82 r65a82 (Nat.lt_of_le_of_lt (by decide : 1+1 ≤ 10000000) constantRoom)
  have r66a82 : (u66 82).toNat = 1 := by
    rw [f66 82 (by decide)]
    exact r65a82
  obtain ⟨u67,t67,write67,f67⟩ := secondaryCommit51 (add (i:=47) (a:=47) (b:=82) t66 (e 66 (by decide)) rfl (by decide) (by decide))
  have val67 : (u67 47).toNat = 3 := by
    rw [write67]
    exact alloc_add_exact val66 r66a82 (Nat.lt_of_le_of_lt (by decide : 2+1 ≤ 10000000) constantRoom)
  have out0 : (u67 0).toNat = 2^(secondary n) := by
    rw [f67 0 (by decide), f66 0 (by decide), f65 0 (by decide)]
    exact val64
  have out45 : (u67 45).toNat = (secondary n) := by
    rw [f67 45 (by decide), f66 45 (by decide), f65 45 (by decide), f64 45 (by decide)]
    exact val63
  have out46 : (u67 46).toNat = n*n := by
    rw [f67 46 (by decide), f66 46 (by decide)]
    exact val65
  refine ⟨u67,t67,out0,out45,out46,val67,?_⟩
  intro k h0 h45 h46 h47
  exact (f67 k h47).trans ((f66 k h47).trans ((f65 k h46).trans ((f64 k h0).trans ((f63 k h45).trans (f62 k h45)))))

#print axioms secondaryBlock61to6751

private theorem secondaryBlock67to7351 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (constantRoom : 10000000 < 2^wordLength n b)
    (lengthRoom : (secondary n)+2 < 2^wordLength n b)
    (halfRoom : ((secondary n)+1)*(n*n/3) < 2^wordLength n b)
    (twiceRoom : ((secondary n)+1)*(n*n/3)+((secondary n)+1)*(n*n/3) < 2^wordLength n b)
    (in45 : (m 45).toNat = (secondary n))
    (in46 : (m 46).toNat = n*n)
    (in47 : (m 47).toNat = 3)
    (in82 : (m 82).toNat = 1)
    (in83 : (m 83).toNat = 0)
    (e : ∀ i, (i < 86) → P.getD (p+i) .reject = (secondarySetup51 p).getD i .reject) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+67,r,m⟩ 6 ⟨p+73,r,u⟩ ∧
      (u 1).toNat = attempts n (secondary n) ∧
      (u 2).toNat = 0 ∧
      (u 3).toNat = 1 ∧
      (u 46).toNat = n*n/3 ∧
      (u 48).toNat = (secondary n)+1 ∧
      (∀ k : Nat, (k ≠ 1) → (k ≠ 2) → (k ≠ 3) → (k ≠ 46) → (k ≠ 48) → u k = m k) := by
  have t67 := beginTrace P ρ (p+67) r m
  obtain ⟨u68,t68,write68,f68⟩ := secondaryCommit51 (prep_div (i:=46) (a:=46) (b:=47) t67 (e 67 (by decide)) rfl (by decide) (by decide))
  have val68 : (u68 46).toNat = n*n/3 := by
    rw [write68]
    exact route_div_exact in46 in47
  have r68a45 : (u68 45).toNat = (secondary n) := by
    rw [f68 45 (by decide)]
    exact in45
  have r68a82 : (u68 82).toNat = 1 := by
    rw [f68 82 (by decide)]
    exact in82
  obtain ⟨u69,t69,write69,f69⟩ := secondaryCommit51 (add (i:=48) (a:=45) (b:=82) t68 (e 68 (by decide)) rfl (by decide) (by decide))
  have val69 : (u69 48).toNat = (secondary n)+1 := by
    rw [write69]
    exact alloc_add_exact r68a45 r68a82 (by omega)
  have r69a46 : (u69 46).toNat = n*n/3 := by
    rw [f69 46 (by decide)]
    exact val68
  obtain ⟨u70,t70,write70,f70⟩ := secondaryCommit51 (mul (i:=1) (a:=48) (b:=46) t69 (e 69 (by decide)) rfl (by decide) (by decide))
  have val70 : (u70 1).toNat = ((secondary n)+1)*(n*n/3) := by
    rw [write70]
    exact route_mul_exact val69 r69a46 halfRoom
  obtain ⟨u71,t71,write71,f71⟩ := secondaryCommit51 (add (i:=1) (a:=1) (b:=1) t70 (e 70 (by decide)) rfl (by decide) (by decide))
  have val71 : (u71 1).toNat = attempts n (secondary n) := by
    rw [write71]
    simpa only [attempts,Nat.pow_two,Nat.two_mul,Nat.add_mul] using alloc_add_exact val70 val70 twiceRoom
  have r71a83 : (u71 83).toNat = 0 := by
    rw [f71 83 (by decide), f70 83 (by decide), f69 83 (by decide), f68 83 (by decide)]
    exact in83
  obtain ⟨u72,t72,write72,f72⟩ := secondaryCommit51 (add (i:=2) (a:=83) (b:=83) t71 (e 71 (by decide)) rfl (by decide) (by decide))
  have val72 : (u72 2).toNat = 0 := by
    rw [write72]
    exact alloc_add_exact r71a83 r71a83 (Nat.lt_of_le_of_lt (by decide : 0+0 ≤ 10000000) constantRoom)
  have r72a82 : (u72 82).toNat = 1 := by
    rw [f72 82 (by decide), f71 82 (by decide), f70 82 (by decide), f69 82 (by decide)]
    exact r68a82
  have r72a83 : (u72 83).toNat = 0 := by
    rw [f72 83 (by decide)]
    exact r71a83
  obtain ⟨u73,t73,write73,f73⟩ := secondaryCommit51 (add (i:=3) (a:=82) (b:=83) t72 (e 72 (by decide)) rfl (by decide) (by decide))
  have val73 : (u73 3).toNat = 1 := by
    rw [write73]
    exact alloc_add_exact r72a82 r72a83 (Nat.lt_of_le_of_lt (by decide : 1+0 ≤ 10000000) constantRoom)
  have out1 : (u73 1).toNat = attempts n (secondary n) := by
    rw [f73 1 (by decide), f72 1 (by decide)]
    exact val71
  have out2 : (u73 2).toNat = 0 := by
    rw [f73 2 (by decide)]
    exact val72
  have out46 : (u73 46).toNat = n*n/3 := by
    rw [f73 46 (by decide), f72 46 (by decide), f71 46 (by decide), f70 46 (by decide)]
    exact r69a46
  have out48 : (u73 48).toNat = (secondary n)+1 := by
    rw [f73 48 (by decide), f72 48 (by decide), f71 48 (by decide), f70 48 (by decide)]
    exact val69
  refine ⟨u73,t73,out1,out2,val73,out46,out48,?_⟩
  intro k h1 h2 h3 h46 h48
  exact (f73 k h3).trans ((f72 k h2).trans ((f71 k h1).trans ((f70 k h1).trans ((f69 k h48).trans (f68 k h46)))))

#print axioms secondaryBlock67to7351

private theorem secondaryBlock73to7851 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (constantRoom : 10000000 < 2^wordLength n b)
    (lengthRoom : (secondary n)+2 < 2^wordLength n b)
    (rootRoom : 1+rootCap (secondary n) < 2^wordLength n b)
    (in45 : (m 45).toNat = (secondary n))
    (in82 : (m 82).toNat = 1)
    (e : ∀ i, (i < 86) → P.getD (p+i) .reject = (secondarySetup51 p).getD i .reject) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+73,r,m⟩ 5 ⟨p+78,r,u⟩ ∧
      (u 44).toNat = 1+rootCap (secondary n) ∧
      (u 47).toNat = 2 ∧
      (∀ k : Nat, (k ≠ 44) → (k ≠ 47) → u k = m k) := by
  have t73 := beginTrace P ρ (p+73) r m
  obtain ⟨u74,t74,write74,f74⟩ := secondaryCommit51 (add (i:=47) (a:=82) (b:=82) t73 (e 73 (by decide)) rfl (by decide) (by decide))
  have val74 : (u74 47).toNat = 2 := by
    rw [write74]
    exact alloc_add_exact in82 in82 (Nat.lt_of_le_of_lt (by decide : 1+1 ≤ 10000000) constantRoom)
  have r74a45 : (u74 45).toNat = (secondary n) := by
    rw [f74 45 (by decide)]
    exact in45
  obtain ⟨u75,t75,write75,f75⟩ := secondaryCommit51 (add (i:=44) (a:=45) (b:=47) t74 (e 74 (by decide)) rfl (by decide) (by decide))
  have val75 : (u75 44).toNat = (secondary n)+2 := by
    rw [write75]
    exact alloc_add_exact r74a45 val74 lengthRoom
  have r75a47 : (u75 47).toNat = 2 := by
    rw [f75 47 (by decide)]
    exact val74
  obtain ⟨u76,t76,write76,f76⟩ := secondaryCommit51 (prep_div (i:=44) (a:=44) (b:=47) t75 (e 75 (by decide)) rfl (by decide) (by decide))
  have val76 : (u76 44).toNat = ((secondary n)+2)/2 := by
    rw [write76]
    exact route_div_exact val75 r75a47
  have r76a82 : (u76 82).toNat = 1 := by
    rw [f76 82 (by decide), f75 82 (by decide), f74 82 (by decide)]
    exact in82
  obtain ⟨u77,t77,write77,f77⟩ := secondaryCommit51 (alloc_shl (i:=44) (a:=82) (b:=44) t76 (e 76 (by decide)) rfl (by decide) (by decide))
  have val77 : (u77 44).toNat = rootCap (secondary n) := by
    rw [write77]
    simpa only [rootCap,Nat.one_mul] using route_shift_exact r76a82 val76 (by rw [Nat.one_mul]; exact (show rootCap (secondary n) < 2^wordLength n b by omega))
  have r77a82 : (u77 82).toNat = 1 := by
    rw [f77 82 (by decide)]
    exact r76a82
  obtain ⟨u78,t78,write78,f78⟩ := secondaryCommit51 (add (i:=44) (a:=44) (b:=82) t77 (e 77 (by decide)) rfl (by decide) (by decide))
  have val78 : (u78 44).toNat = 1+rootCap (secondary n) := by
    rw [write78]
    simpa only [Nat.add_comm] using alloc_add_exact val77 r77a82 (by omega : rootCap (secondary n)+1 < 2^wordLength n b)
  have out47 : (u78 47).toNat = 2 := by
    rw [f78 47 (by decide), f77 47 (by decide), f76 47 (by decide)]
    exact r75a47
  refine ⟨u78,t78,val78,out47,?_⟩
  intro k h44 h47
  exact (f78 k h44).trans ((f77 k h44).trans ((f76 k h44).trans ((f75 k h44).trans (f74 k h47))))

#print axioms secondaryBlock73to7851

private theorem secondaryBlock78to8251 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (quadRoom : n*n < 2^wordLength n b)
    (cubeRoom : n^3 < 2^wordLength n b)
    (prodRoom : (1+rootCap (secondary n))*n^3 < 2^wordLength n b)
    (debitRoom : secondaryDebit51 n < 2^wordLength n b)
    (in44 : (m 44).toNat = 1+rootCap (secondary n))
    (in82 : (m 82).toNat = 1)
    (in126 : (m 126).toNat = n)
    (e : ∀ i, (i < 86) → P.getD (p+i) .reject = (secondarySetup51 p).getD i .reject) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+78,r,m⟩ 4 ⟨p+82,r,u⟩ ∧
      (u 44).toNat = secondaryDebit51 n ∧
      (u 46).toNat = n^3 ∧
      (∀ k : Nat, (k ≠ 44) → (k ≠ 46) → u k = m k) := by
  have t78 := beginTrace P ρ (p+78) r m
  obtain ⟨u79,t79,write79,f79⟩ := secondaryCommit51 (mul (i:=46) (a:=126) (b:=126) t78 (e 78 (by decide)) rfl (by decide) (by decide))
  have val79 : (u79 46).toNat = n*n := by
    rw [write79]
    exact route_mul_exact in126 in126 quadRoom
  have r79a126 : (u79 126).toNat = n := by
    rw [f79 126 (by decide)]
    exact in126
  obtain ⟨u80,t80,write80,f80⟩ := secondaryCommit51 (mul (i:=46) (a:=46) (b:=126) t79 (e 79 (by decide)) rfl (by decide) (by decide))
  have val80 : (u80 46).toNat = n^3 := by
    rw [write80]
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using route_mul_exact val79 r79a126 (by simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using cubeRoom)
  have r80a44 : (u80 44).toNat = 1+rootCap (secondary n) := by
    rw [f80 44 (by decide), f79 44 (by decide)]
    exact in44
  obtain ⟨u81,t81,write81,f81⟩ := secondaryCommit51 (mul (i:=44) (a:=44) (b:=46) t80 (e 80 (by decide)) rfl (by decide) (by decide))
  have val81 : (u81 44).toNat = (1+rootCap (secondary n))*n^3 := by
    rw [write81]
    exact route_mul_exact r80a44 val80 prodRoom
  have r81a82 : (u81 82).toNat = 1 := by
    rw [f81 82 (by decide), f80 82 (by decide), f79 82 (by decide)]
    exact in82
  obtain ⟨u82,t82,write82,f82⟩ := secondaryCommit51 (add (i:=44) (a:=44) (b:=82) t81 (e 81 (by decide)) rfl (by decide) (by decide))
  have val82 : (u82 44).toNat = secondaryDebit51 n := by
    rw [write82]
    simpa only [secondaryDebit51,Nat.mul_comm,Nat.add_comm] using alloc_add_exact val81 r81a82 (by simpa only [secondaryDebit51,Nat.mul_comm,Nat.add_comm] using debitRoom)
  have out46 : (u82 46).toNat = n^3 := by
    rw [f82 46 (by decide), f81 46 (by decide)]
    exact val80
  refine ⟨u82,t82,val82,out46,?_⟩
  intro k h44 h46
  exact (f82 k h44).trans ((f81 k h44).trans ((f80 k h46).trans (f79 k h46)))

#print axioms secondaryBlock78to8251

/-- The setup is deterministic. On sufficient actual fuel, it neither draws
nor rejects, initializes the exact existing capped prime sampler, and debits
the full frozen amount. Only the listed scratch cells can change. -/
theorem secondary_setup_trace51 {n b p : Nat} {P : List Instr}
    {m ρ : Mem (wordLength n b)}
    (hn : 1024≤n) (count : (m 126).toNat=n)
    (oneA : (m 82).toNat=1) (zeroA : m 83=0)
    (fuel : secondaryDebit51 n≤(m 23).toNat)
    (e : ∀ i, i<86 → P.getD (p+i) .reject=(secondarySetup51 p).getD i .reject)
    (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 85 ⟨p+86,r,u⟩ ∧
      PrimeState u (secondary n) (attempts n (secondary n)) ∧
      (u 23).toNat=(m 23).toNat-secondaryDebit51 n ∧
      (∀ i : Nat, (7 ≤ i) → (i ≠ 23) → ((i < 44) ∨ (48 < i)) → u i = m i) := by
  let L := secondary n
  have hL : L+1≤n := (frozen_primes hn).2.2.2
  have hL2 : 20≤L := (frozen_primes hn).2.2.1
  have hw : 0<wordLength n b := by unfold wordLength; omega
  have scalar : 10000000*(n+1)<2^wordLength n b := by
    have hp : n+1≤2^n := Nat.lt_two_pow_self
    have h := Nat.mul_le_mul (show 10000000≤2^24 by decide) hp
    rw [←Nat.pow_add] at h
    exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega))
  have debitRoom : secondaryDebit51 n<2^wordLength n b :=
    fuel.trans_lt (m 23).isLt
  have prodLe : n^3≤n^3*(1+rootCap L) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have cubeRoom : n^3<2^wordLength n b := by
    change 1+n^3*(1+rootCap L)<_ at debitRoom
    omega
  have quadLe : n*n≤n^3 := by
    rw [←Nat.pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have quadRoom : n*n<2^wordLength n b := quadLe.trans_lt cubeRoom
  have hA := attempt_cap (n:=n) (L:=L) (by omega) (by omega)
  have twiceRoom : (L+1)*(n*n/3)+(L+1)*(n*n/3)<2^wordLength n b := by
    have h : (L+1)*(n*n/3)+(L+1)*(n*n/3)=attempts n L := by
      simp only [attempts,Nat.pow_two,Nat.two_mul,Nat.add_mul]
    rw [h]
    exact hA.trans_lt cubeRoom
  have halfRoom : (L+1)*(n*n/3)<2^wordLength n b := by omega
  have divRoom : n*n/3<2^wordLength n b := (Nat.div_le_self _ _).trans_lt quadRoom
  have primeRoom : 2*2^L+2<2^wordLength n b := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show L≤n by omega)
    have pos : 0<2^n := Nat.pow_pos (by decide)
    calc
      _ ≤ 4*2^n := by omega
      _ = 2^(2+n) := by rw [Nat.pow_add]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)
  have rootLe : rootCap L≤2^L := by
    unfold rootCap
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have rootRoom : 1+rootCap L<2^wordLength n b := by omega
  have prodRoom : (1+rootCap L)*n^3<2^wordLength n b := by
    change 1+n^3*(1+rootCap L)<_ at debitRoom
    rw [Nat.mul_comm]
    omega
  have constantRoom : 10000000 < 2^wordLength n b := by
    have hb : 10000000 ≤ 10000000*(n+1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 10000000 (Nat.succ_pos n)
    exact hb.trans_lt scalar
  have multiplyRoom : 286202*n < 2^wordLength n b := by
    have hb : 286202*n ≤ 10000000*n := Nat.mul_le_mul_right n (by decide)
    have hc : 10000000*n ≤ 10000000*(n+1) := Nat.mul_le_mul_left _ (by omega)
    exact hb.trans_lt (hc.trans_lt scalar)
  have primeWordRoom : 2^secondary n < 2^wordLength n b := by
    change 2^L < _
    omega
  have lengthRoom : secondary n+2 < 2^wordLength n b := by
    change L+2 < _
    omega
  have hv83 : (m 83).toNat=0 := by simp [zeroA]
  obtain ⟨B1,T1,B1r45,F1⟩ :=
    secondaryBlock0to851 (n:=n) (b:=b) (m:=m) (ρ:=ρ) hw constantRoom oneA e r
  have B1r82 : (B1 82).toNat = 1 := by
    rw [F1 82 (by decide)]
    exact oneA
  obtain ⟨B2,T2,B2r45,F2⟩ :=
    secondaryBlock8to1651 (n:=n) (b:=b) (m:=B1) (ρ:=ρ) constantRoom B1r45 B1r82 e r
  have B2r82 : (B2 82).toNat = 1 := by
    rw [F2 82 (by decide), F1 82 (by decide)]
    exact oneA
  obtain ⟨B3,T3,B3r45,F3⟩ :=
    secondaryBlock16to2451 (n:=n) (b:=b) (m:=B2) (ρ:=ρ) constantRoom B2r45 B2r82 e r
  have B3r82 : (B3 82).toNat = 1 := by
    rw [F3 82 (by decide), F2 82 (by decide), F1 82 (by decide)]
    exact oneA
  obtain ⟨B4,T4,B4r45,F4⟩ :=
    secondaryBlock24to3051 (n:=n) (b:=b) (m:=B3) (ρ:=ρ) constantRoom B3r45 B3r82 e r
  have B4r82 : (B4 82).toNat = 1 := by
    rw [F4 82 (by decide), F3 82 (by decide), F2 82 (by decide), F1 82 (by decide)]
    exact oneA
  obtain ⟨B5,T5,B5r46,F5⟩ :=
    secondaryBlock30to3851 (n:=n) (b:=b) (m:=B4) (ρ:=ρ) hw constantRoom B4r82 e r
  have B5r82 : (B5 82).toNat = 1 := by
    rw [F5 82 (by decide), F4 82 (by decide), F3 82 (by decide), F2 82 (by decide), F1 82 (by decide)]
    exact oneA
  obtain ⟨B6,T6,B6r46,F6⟩ :=
    secondaryBlock38to4651 (n:=n) (b:=b) (m:=B5) (ρ:=ρ) constantRoom B5r46 B5r82 e r
  have B6r82 : (B6 82).toNat = 1 := by
    rw [F6 82 (by decide), F5 82 (by decide), F4 82 (by decide), F3 82 (by decide), F2 82 (by decide), F1 82 (by decide)]
    exact oneA
  obtain ⟨B7,T7,B7r46,F7⟩ :=
    secondaryBlock46to5451 (n:=n) (b:=b) (m:=B6) (ρ:=ρ) constantRoom B6r46 B6r82 e r
  obtain ⟨B8,T8,B8r46,F8⟩ :=
    secondaryBlock54to6151 (n:=n) (b:=b) (m:=B7) (ρ:=ρ) constantRoom B7r46 e r
  have B8r45 : (B8 45).toNat = 286202 := by
    rw [F8 45 (by decide), F7 45 (by decide), F6 45 (by decide), F5 45 (by decide)]
    exact B4r45
  have B8r82 : (B8 82).toNat = 1 := by
    rw [F8 82 (by decide), F7 82 (by decide), F6 82 (by decide), F5 82 (by decide), F4 82 (by decide), F3 82 (by decide), F2 82 (by decide), F1 82 (by decide)]
    exact oneA
  have B8r126 : (B8 126).toNat = n := by
    rw [F8 126 (by decide), F7 126 (by decide), F6 126 (by decide), F5 126 (by decide), F4 126 (by decide), F3 126 (by decide), F2 126 (by decide), F1 126 (by decide)]
    exact count
  obtain ⟨B9,T9,B9r0,B9r45,B9r46,B9r47,F9⟩ :=
    secondaryBlock61to6751 (n:=n) (b:=b) (m:=B8) (ρ:=ρ) constantRoom multiplyRoom primeWordRoom quadRoom B8r45 B8r46 B8r82 B8r126 e r
  have B9r82 : (B9 82).toNat = 1 := by
    rw [F9 82 (by decide) (by decide) (by decide) (by decide), F8 82 (by decide), F7 82 (by decide), F6 82 (by decide), F5 82 (by decide), F4 82 (by decide), F3 82 (by decide), F2 82 (by decide), F1 82 (by decide)]
    exact oneA
  have B9r83 : (B9 83).toNat = 0 := by
    rw [F9 83 (by decide) (by decide) (by decide) (by decide), F8 83 (by decide), F7 83 (by decide), F6 83 (by decide), F5 83 (by decide), F4 83 (by decide), F3 83 (by decide), F2 83 (by decide), F1 83 (by decide)]
    exact hv83
  obtain ⟨B10,T10,B10r1,B10r2,B10r3,B10r46,B10r48,F10⟩ :=
    secondaryBlock67to7351 (n:=n) (b:=b) (m:=B9) (ρ:=ρ) constantRoom lengthRoom halfRoom twiceRoom B9r45 B9r46 B9r47 B9r82 B9r83 e r
  have B10r45 : (B10 45).toNat = (secondary n) := by
    rw [F10 45 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact B9r45
  have B10r82 : (B10 82).toNat = 1 := by
    rw [F10 82 (by decide) (by decide) (by decide) (by decide) (by decide), F9 82 (by decide) (by decide) (by decide) (by decide), F8 82 (by decide), F7 82 (by decide), F6 82 (by decide), F5 82 (by decide), F4 82 (by decide), F3 82 (by decide), F2 82 (by decide), F1 82 (by decide)]
    exact oneA
  obtain ⟨B11,T11,B11r44,B11r47,F11⟩ :=
    secondaryBlock73to7851 (n:=n) (b:=b) (m:=B10) (ρ:=ρ) constantRoom lengthRoom rootRoom B10r45 B10r82 e r
  have B11r82 : (B11 82).toNat = 1 := by
    rw [F11 82 (by decide) (by decide), F10 82 (by decide) (by decide) (by decide) (by decide) (by decide), F9 82 (by decide) (by decide) (by decide) (by decide), F8 82 (by decide), F7 82 (by decide), F6 82 (by decide), F5 82 (by decide), F4 82 (by decide), F3 82 (by decide), F2 82 (by decide), F1 82 (by decide)]
    exact oneA
  have B11r126 : (B11 126).toNat = n := by
    rw [F11 126 (by decide) (by decide), F10 126 (by decide) (by decide) (by decide) (by decide) (by decide), F9 126 (by decide) (by decide) (by decide) (by decide), F8 126 (by decide), F7 126 (by decide), F6 126 (by decide), F5 126 (by decide), F4 126 (by decide), F3 126 (by decide), F2 126 (by decide), F1 126 (by decide)]
    exact count
  obtain ⟨B12,T12,B12r44,B12r46,F12⟩ :=
    secondaryBlock78to8251 (n:=n) (b:=b) (m:=B11) (ρ:=ρ) quadRoom cubeRoom prodRoom debitRoom B11r44 B11r82 B11r126 e r
  have t82 : Traced P ρ ⟨p,r,m⟩ 82 ⟨p+82,r,B12⟩ :=
    (((((((((((T1).join T2).join T3).join T4).join T5).join T6).join T7).join T8).join T9).join T10).join T11).join T12
  have frame82 (i : Nat) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) (h3 : i ≠ 3) (h44 : i ≠ 44) (h45 : i ≠ 45) (h46 : i ≠ 46) (h47 : i ≠ 47) (h48 : i ≠ 48) : B12 i = m i := by
    exact (F12 i h44 h46).trans ((F11 i h44 h47).trans ((F10 i h1 h2 h3 h46 h48).trans ((F9 i h0 h45 h46 h47).trans ((F8 i h46).trans ((F7 i h46).trans ((F6 i h46).trans ((F5 i h46).trans ((F4 i h45).trans ((F3 i h45).trans ((F2 i h45).trans (F1 i h45)))))))))))
  have val0 : (B12 0).toNat = 2^(secondary n) := by
    rw [F12 0 (by decide) (by decide), F11 0 (by decide) (by decide), F10 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact B9r0
  have val1 : (B12 1).toNat = attempts n (secondary n) := by
    rw [F12 1 (by decide) (by decide), F11 1 (by decide) (by decide)]
    exact B10r1
  have val2 : (B12 2).toNat = 0 := by
    rw [F12 2 (by decide) (by decide), F11 2 (by decide) (by decide)]
    exact B10r2
  have val3 : (B12 3).toNat = 1 := by
    rw [F12 3 (by decide) (by decide), F11 3 (by decide) (by decide)]
    exact B10r3
  have val44 : (B12 44).toNat = secondaryDebit51 n := by
    exact B12r44
  have fuelCell : B12 23 = m 23 := frame82 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hno : ¬ B12 23 < B12 44 := by
    rw [BitVec.lt_def,fuelCell,val44]
    omega
  have t83 := branch (a:=23) (b:=44) (i:=p+85) t82 (e 82 (by decide)) (by decide) (by decide)
  rw [if_neg hno] at t83
  obtain ⟨z,t84,write23,fz⟩ := secondaryCommit51 (sub (i:=23) (a:=23) (b:=44) t83 (e 83 (by decide)) rfl (by decide) (by decide))
  have hz82 : (z 82).toNat = 1 := by
    rw [fz 82 (by decide),frame82 82 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact oneA
  have hz83 : z 83 = 0 := by
    rw [fz 83 (by decide),frame82 83 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact zeroA
  have hz83n : (z 83).toNat = 0 := by simp [hz83]
  have hjump : z 83 < z 82 := by rw [BitVec.lt_def,hz82,hz83n]; decide
  have t85 := branch (a:=83) (b:=82) (i:=p+86) t84 (e 84 (by decide)) (by decide) (by decide)
  rw [if_pos hjump] at t85
  refine ⟨z,t85,⟨?_,?_,?_,?_,primeRoom⟩,?_,?_⟩
  · rw [fz 0 (by decide)]; exact val0
  · rw [fz 1 (by decide)]; exact val1
  · rw [fz 2 (by decide)]; exact val2
  · rw [fz 3 (by decide)]; exact val3
  · rw [write23,fuelCell]
    exact route_sub_exact rfl val44 fuel
  · intro i hi h23 hs
    exact (fz i h23).trans (frame82 i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

#print axioms secondary_setup_trace51

/-- End-to-end physical second-prime and shift on the exact decoder event.
The prime sampler consumes all rejected words and exactly one shift word,
even if the shift is outside the accepted prime. No row is resampled. -/
theorem secondary_draw_trace51 {n b : Nat} (pre tail : List Instr)
    (ρ m : Mem (wordLength n b)) (r z s : Nat)
    (hn : 1024≤n) (count : (m 126).toNat=n)
    (oneA : (m 82).toNat=1) (zeroA : m 83=0)
    (fuel : secondaryDebit51 n≤(m 23).toNat)
    (h : Stage51.Probability.firstGood ρ (2^secondary n)
      (primeTest (secondary n)) (attempts n (secondary n)) r=some (z,s)) :
    let p := pre.length
    let P := pre ++ (aliasSecondaryCode51 p ++ tail)
    ∃ j<attempts n (secondary n), ∃ t≤89+(12+6*rootCap (secondary n))*(j+1), ∃ u,
      s=r+j+1 ∧ Traced P ρ ⟨p,r,m⟩ t ⟨p+105,s+1,u⟩ ∧
      (u 47).toNat=candidate (secondary n) z ∧
      (u 48).toNat=(ρ s).toNat%2^(secondary n+1) ∧
      (u 23).toNat=(m 23).toNat-secondaryDebit51 n ∧
      (∀ i : Nat, (7 ≤ i) → (i ≠ 23) → ((i < 44) ∨ (48 < i)) → u i = m i) := by
  dsimp only
  let p := pre.length
  let P := pre ++ (aliasSecondaryCode51 p ++ tail)
  let L := secondary n
  let pre' := pre ++ secondarySetup51 p
  let tail' := secondaryShift51 ++ tail
  have hp : pre'.length=p+86 := by simp [pre',p,secondarySetup51_length]
  have e : ∀ i, i<86 → P.getD (p+i) .reject=(secondarySetup51 p).getD i .reject := by
    intro i hi
    have eq : P=pre ++ (secondarySetup51 p ++ (primeCode (p+86) ++ secondaryShift51 ++ tail)) := by
      simp [P,aliasSecondaryCode51,List.append_assoc]
    rw [eq]
    exact fixed_loc pre _ _ p i rfl (by rw [secondarySetup51_length]; exact hi)
  obtain ⟨j,hj,hs,hz,hbad,hok⟩ :=
    Stage51.Probability.firstGood_physical ρ (primeTest L) h
  obtain ⟨u,tu,st,uf,frame⟩ :=
    secondary_setup_trace51 (ρ:=ρ) hn count oneA zeroA fuel e r
  have eq : P=splice pre' primeCode tail' := by
    simp [P,aliasSecondaryCode51,splice,pre',tail',hp,List.append_assoc]
  obtain ⟨k,hk,v,tv,sv,fv,qv⟩ :=
    prime_success_trace pre' tail' st hj r hbad (by rw [←hz]; exact hok)
  rw [←eq,hp] at tv
  have tv' : Traced P ρ ⟨p+86,r,u⟩ k ⟨p+101,s,v⟩ := by
    simpa only [←hs,show p+86+15=p+101 by omega] using tv
  have qv' : (v 4).toNat=candidate L z := by rw [qv,←hz]
  have zv : v 83=0 := (fv 83 (by decide)).trans ((frame 83 (by decide) (by decide) (Or.inr (by decide))).trans zeroA)
  let pre'' := pre' ++ primeCode (p+86)
  have hp' : pre''.length=p+101 := by
    simp only [pre'',List.length_append,hp,show (primeCode (p+86)).length=15 from rfl] <;> omega
  have es : ∀ i, i<4 → P.getD (p+101+i) .reject=secondaryShift51.getD i .reject := by
    intro i hi
    have eq' : P=pre'' ++ (secondaryShift51 ++ tail) := by
      simp [P,aliasSecondaryCode51,pre'',pre',List.append_assoc]
    rw [eq']
    exact fixed_loc pre'' _ _ (p+101) i hp' hi
  obtain ⟨out,tshift,qp,yp,fo⟩ := secondary_shift_trace51 (ρ:=ρ) sv qv' zv es s
  refine ⟨j,hj,85+k+4,by omega,out,hs,?_,qp,yp,?_,?_⟩
  · simpa only [show p+101+4=p+105 by omega] using (tu.join tv').join tshift
  · rw [fo 23 (by decide) (by decide) (by decide),fv 23 (by decide),uf]
  · intro i hi hf hs
    exact (fo i (by omega) (by omega) (by omega)).trans ((fv i hi).trans (frame i hi hf hs))

#print axioms secondary_draw_trace51
end Stage51.Composition
