import PackedKeys51

/-! Frozen dimensions, computed from the sealed n (cell 126).
    The constants are literal instruction sequences, not preloaded words.
    This preserves the original frozen parameters from Stage49.Frozen. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage48.Watchdog (patch patchState)
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m : Mem w}

theorem prep_div {s : Config w} {j pc r i a b : Nat} {ρ : Mem w}
    (h : Traced P ρ s j ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .div i a b) (ok : Stage49.Lock.bad i = false)
    (ha : a ≠ 8) (hb : b ≠ 8) :
    Traced P ρ s (j+1) ⟨pc+1,r,wr m i (m a / m b)⟩ := by
  have hi : i ≠ 8 := by intro he; subst i; contradiction
  apply h.join
  apply Stage49.Recovery.traced
  · rw [tick,e]; rfl
  · rw [e]; simp [Stage49.Lock.allowed,Stage49.Lock.blocked,Stage49.Lock.addrOK,ok]
  · intro B; rw [e]; rfl
  · intro B
    have hu : patch m B a = m a := by simp [patch,ha]
    have hv : patch m B b = m b := by simp [patch,hb]
    rw [tick,e]; simp only [patchState,hu,hv,← Stage49.Recovery.move _ _ _ _ hi]; rfl

def literal487 : List Instr := [.one 82, .one 69, .add 69 69 69, .add 69 69 82, .add 69 69 69, .add 69 69 82, .add 69 69 69, .add 69 69 82, .add 69 69 69, .add 69 69 69, .add 69 69 69, .add 69 69 82, .add 69 69 69, .add 69 69 82, .add 69 69 69, .add 69 69 82]

theorem literal487_trace (hw : 0 < w) (room : 487 < 2^w)
    (e : ∀ i, i < 16 → P.getD (p+i) .reject = literal487.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 16 ⟨p+16,r,u⟩ ∧
      (u 69).toNat = 487 ∧ (u 82).toNat = 1 ∧
      ∀ i, i ≠ 69 → i ≠ 82 → u i = m i := by
  let v0 : BitVec w := 1
  have hv0 : v0.toNat = 1 := BitVec.toNat_one hw
  let v1 := v0+v0
  have hv1 : v1.toNat = 2 := by
    have hh := alloc_add_exact hv0 hv0 (show 1+1 < 2^w by omega)
    exact hh
  let v2 := v1+v0
  have hv2 : v2.toNat = 3 := by
    have hh := alloc_add_exact hv1 hv0 (show 2+1 < 2^w by omega)
    exact hh
  let v3 := v2+v2
  have hv3 : v3.toNat = 6 := by
    have hh := alloc_add_exact hv2 hv2 (show 3+3 < 2^w by omega)
    exact hh
  let v4 := v3+v0
  have hv4 : v4.toNat = 7 := by
    have hh := alloc_add_exact hv3 hv0 (show 6+1 < 2^w by omega)
    exact hh
  let v5 := v4+v4
  have hv5 : v5.toNat = 14 := by
    have hh := alloc_add_exact hv4 hv4 (show 7+7 < 2^w by omega)
    exact hh
  let v6 := v5+v0
  have hv6 : v6.toNat = 15 := by
    have hh := alloc_add_exact hv5 hv0 (show 14+1 < 2^w by omega)
    exact hh
  let v7 := v6+v6
  have hv7 : v7.toNat = 30 := by
    have hh := alloc_add_exact hv6 hv6 (show 15+15 < 2^w by omega)
    exact hh
  let v8 := v7+v7
  have hv8 : v8.toNat = 60 := by
    have hh := alloc_add_exact hv7 hv7 (show 30+30 < 2^w by omega)
    exact hh
  let v9 := v8+v8
  have hv9 : v9.toNat = 120 := by
    have hh := alloc_add_exact hv8 hv8 (show 60+60 < 2^w by omega)
    exact hh
  let v10 := v9+v0
  have hv10 : v10.toNat = 121 := by
    have hh := alloc_add_exact hv9 hv0 (show 120+1 < 2^w by omega)
    exact hh
  let v11 := v10+v10
  have hv11 : v11.toNat = 242 := by
    have hh := alloc_add_exact hv10 hv10 (show 121+121 < 2^w by omega)
    exact hh
  let v12 := v11+v0
  have hv12 : v12.toNat = 243 := by
    have hh := alloc_add_exact hv11 hv0 (show 242+1 < 2^w by omega)
    exact hh
  let v13 := v12+v12
  have hv13 : v13.toNat = 486 := by
    have hh := alloc_add_exact hv12 hv12 (show 243+243 < 2^w by omega)
    exact hh
  let v14 := v13+v0
  have hv14 : v14.toNat = 487 := by
    have hh := alloc_add_exact hv13 hv0 (show 486+1 < 2^w by omega)
    exact hh
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := one (i:=69) t1 (e 1 (by decide)) rfl
  have t3 := add (i:=69) (a:=69) (b:=69) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=69) (a:=69) (b:=82) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=69) (a:=69) (b:=69) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := add (i:=69) (a:=69) (b:=82) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  have t7 := add (i:=69) (a:=69) (b:=69) t6 (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := add (i:=69) (a:=69) (b:=82) t7 (e 7 (by decide)) rfl (by decide) (by decide)
  have t9 := add (i:=69) (a:=69) (b:=69) t8 (e 8 (by decide)) rfl (by decide) (by decide)
  have t10 := add (i:=69) (a:=69) (b:=69) t9 (e 9 (by decide)) rfl (by decide) (by decide)
  have t11 := add (i:=69) (a:=69) (b:=69) t10 (e 10 (by decide)) rfl (by decide) (by decide)
  have t12 := add (i:=69) (a:=69) (b:=82) t11 (e 11 (by decide)) rfl (by decide) (by decide)
  have t13 := add (i:=69) (a:=69) (b:=69) t12 (e 12 (by decide)) rfl (by decide) (by decide)
  have t14 := add (i:=69) (a:=69) (b:=82) t13 (e 13 (by decide)) rfl (by decide) (by decide)
  have t15 := add (i:=69) (a:=69) (b:=69) t14 (e 14 (by decide)) rfl (by decide) (by decide)
  have t16 := add (i:=69) (a:=69) (b:=82) t15 (e 15 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t16,?_,?_,?_⟩
  · simpa [wr,v14,v13,v12,v11,v10,v9,v8,v7,v6,v5,v4,v3,v2,v1,v0] using hv14
  · simpa [wr,v0] using hv0
  · intro i ha hb; simp [wr,ha,hb]

def literal1000 : List Instr := [.one 82, .one 70, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 70, .add 70 70 70]

theorem literal1000_trace (hw : 0 < w) (room : 1000 < 2^w)
    (e : ∀ i, i < 16 → P.getD (p+i) .reject = literal1000.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 16 ⟨p+16,r,u⟩ ∧
      (u 70).toNat = 1000 ∧ (u 82).toNat = 1 ∧
      ∀ i, i ≠ 70 → i ≠ 82 → u i = m i := by
  let v0 : BitVec w := 1
  have hv0 : v0.toNat = 1 := BitVec.toNat_one hw
  let v1 := v0+v0
  have hv1 : v1.toNat = 2 := by
    have hh := alloc_add_exact hv0 hv0 (show 1+1 < 2^w by omega)
    exact hh
  let v2 := v1+v0
  have hv2 : v2.toNat = 3 := by
    have hh := alloc_add_exact hv1 hv0 (show 2+1 < 2^w by omega)
    exact hh
  let v3 := v2+v2
  have hv3 : v3.toNat = 6 := by
    have hh := alloc_add_exact hv2 hv2 (show 3+3 < 2^w by omega)
    exact hh
  let v4 := v3+v0
  have hv4 : v4.toNat = 7 := by
    have hh := alloc_add_exact hv3 hv0 (show 6+1 < 2^w by omega)
    exact hh
  let v5 := v4+v4
  have hv5 : v5.toNat = 14 := by
    have hh := alloc_add_exact hv4 hv4 (show 7+7 < 2^w by omega)
    exact hh
  let v6 := v5+v0
  have hv6 : v6.toNat = 15 := by
    have hh := alloc_add_exact hv5 hv0 (show 14+1 < 2^w by omega)
    exact hh
  let v7 := v6+v6
  have hv7 : v7.toNat = 30 := by
    have hh := alloc_add_exact hv6 hv6 (show 15+15 < 2^w by omega)
    exact hh
  let v8 := v7+v0
  have hv8 : v8.toNat = 31 := by
    have hh := alloc_add_exact hv7 hv0 (show 30+1 < 2^w by omega)
    exact hh
  let v9 := v8+v8
  have hv9 : v9.toNat = 62 := by
    have hh := alloc_add_exact hv8 hv8 (show 31+31 < 2^w by omega)
    exact hh
  let v10 := v9+v9
  have hv10 : v10.toNat = 124 := by
    have hh := alloc_add_exact hv9 hv9 (show 62+62 < 2^w by omega)
    exact hh
  let v11 := v10+v0
  have hv11 : v11.toNat = 125 := by
    have hh := alloc_add_exact hv10 hv0 (show 124+1 < 2^w by omega)
    exact hh
  let v12 := v11+v11
  have hv12 : v12.toNat = 250 := by
    have hh := alloc_add_exact hv11 hv11 (show 125+125 < 2^w by omega)
    exact hh
  let v13 := v12+v12
  have hv13 : v13.toNat = 500 := by
    have hh := alloc_add_exact hv12 hv12 (show 250+250 < 2^w by omega)
    exact hh
  let v14 := v13+v13
  have hv14 : v14.toNat = 1000 := by
    have hh := alloc_add_exact hv13 hv13 (show 500+500 < 2^w by omega)
    exact hh
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := one (i:=70) t1 (e 1 (by decide)) rfl
  have t3 := add (i:=70) (a:=70) (b:=70) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=70) (a:=70) (b:=82) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=70) (a:=70) (b:=70) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := add (i:=70) (a:=70) (b:=82) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  have t7 := add (i:=70) (a:=70) (b:=70) t6 (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := add (i:=70) (a:=70) (b:=82) t7 (e 7 (by decide)) rfl (by decide) (by decide)
  have t9 := add (i:=70) (a:=70) (b:=70) t8 (e 8 (by decide)) rfl (by decide) (by decide)
  have t10 := add (i:=70) (a:=70) (b:=82) t9 (e 9 (by decide)) rfl (by decide) (by decide)
  have t11 := add (i:=70) (a:=70) (b:=70) t10 (e 10 (by decide)) rfl (by decide) (by decide)
  have t12 := add (i:=70) (a:=70) (b:=70) t11 (e 11 (by decide)) rfl (by decide) (by decide)
  have t13 := add (i:=70) (a:=70) (b:=82) t12 (e 12 (by decide)) rfl (by decide) (by decide)
  have t14 := add (i:=70) (a:=70) (b:=70) t13 (e 13 (by decide)) rfl (by decide) (by decide)
  have t15 := add (i:=70) (a:=70) (b:=70) t14 (e 14 (by decide)) rfl (by decide) (by decide)
  have t16 := add (i:=70) (a:=70) (b:=70) t15 (e 15 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t16,?_,?_,?_⟩
  · simpa [wr,v14,v13,v12,v11,v10,v9,v8,v7,v6,v5,v4,v3,v2,v1,v0] using hv14
  · simpa [wr,v0] using hv0
  · intro i ha hb; simp [wr,ha,hb]

def literal5981 : List Instr := [.one 82, .one 71, .add 71 71 71, .add 71 71 71, .add 71 71 82, .add 71 71 71, .add 71 71 82, .add 71 71 71, .add 71 71 82, .add 71 71 71, .add 71 71 71, .add 71 71 82, .add 71 71 71, .add 71 71 71, .add 71 71 82, .add 71 71 71, .add 71 71 82, .add 71 71 71, .add 71 71 82, .add 71 71 71, .add 71 71 71, .add 71 71 82]

theorem literal5981_trace (hw : 0 < w) (room : 5981 < 2^w)
    (e : ∀ i, i < 22 → P.getD (p+i) .reject = literal5981.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 22 ⟨p+22,r,u⟩ ∧
      (u 71).toNat = 5981 ∧ (u 82).toNat = 1 ∧
      ∀ i, i ≠ 71 → i ≠ 82 → u i = m i := by
  let v0 : BitVec w := 1
  have hv0 : v0.toNat = 1 := BitVec.toNat_one hw
  let v1 := v0+v0
  have hv1 : v1.toNat = 2 := by
    have hh := alloc_add_exact hv0 hv0 (show 1+1 < 2^w by omega)
    exact hh
  let v2 := v1+v1
  have hv2 : v2.toNat = 4 := by
    have hh := alloc_add_exact hv1 hv1 (show 2+2 < 2^w by omega)
    exact hh
  let v3 := v2+v0
  have hv3 : v3.toNat = 5 := by
    have hh := alloc_add_exact hv2 hv0 (show 4+1 < 2^w by omega)
    exact hh
  let v4 := v3+v3
  have hv4 : v4.toNat = 10 := by
    have hh := alloc_add_exact hv3 hv3 (show 5+5 < 2^w by omega)
    exact hh
  let v5 := v4+v0
  have hv5 : v5.toNat = 11 := by
    have hh := alloc_add_exact hv4 hv0 (show 10+1 < 2^w by omega)
    exact hh
  let v6 := v5+v5
  have hv6 : v6.toNat = 22 := by
    have hh := alloc_add_exact hv5 hv5 (show 11+11 < 2^w by omega)
    exact hh
  let v7 := v6+v0
  have hv7 : v7.toNat = 23 := by
    have hh := alloc_add_exact hv6 hv0 (show 22+1 < 2^w by omega)
    exact hh
  let v8 := v7+v7
  have hv8 : v8.toNat = 46 := by
    have hh := alloc_add_exact hv7 hv7 (show 23+23 < 2^w by omega)
    exact hh
  let v9 := v8+v8
  have hv9 : v9.toNat = 92 := by
    have hh := alloc_add_exact hv8 hv8 (show 46+46 < 2^w by omega)
    exact hh
  let v10 := v9+v0
  have hv10 : v10.toNat = 93 := by
    have hh := alloc_add_exact hv9 hv0 (show 92+1 < 2^w by omega)
    exact hh
  let v11 := v10+v10
  have hv11 : v11.toNat = 186 := by
    have hh := alloc_add_exact hv10 hv10 (show 93+93 < 2^w by omega)
    exact hh
  let v12 := v11+v11
  have hv12 : v12.toNat = 372 := by
    have hh := alloc_add_exact hv11 hv11 (show 186+186 < 2^w by omega)
    exact hh
  let v13 := v12+v0
  have hv13 : v13.toNat = 373 := by
    have hh := alloc_add_exact hv12 hv0 (show 372+1 < 2^w by omega)
    exact hh
  let v14 := v13+v13
  have hv14 : v14.toNat = 746 := by
    have hh := alloc_add_exact hv13 hv13 (show 373+373 < 2^w by omega)
    exact hh
  let v15 := v14+v0
  have hv15 : v15.toNat = 747 := by
    have hh := alloc_add_exact hv14 hv0 (show 746+1 < 2^w by omega)
    exact hh
  let v16 := v15+v15
  have hv16 : v16.toNat = 1494 := by
    have hh := alloc_add_exact hv15 hv15 (show 747+747 < 2^w by omega)
    exact hh
  let v17 := v16+v0
  have hv17 : v17.toNat = 1495 := by
    have hh := alloc_add_exact hv16 hv0 (show 1494+1 < 2^w by omega)
    exact hh
  let v18 := v17+v17
  have hv18 : v18.toNat = 2990 := by
    have hh := alloc_add_exact hv17 hv17 (show 1495+1495 < 2^w by omega)
    exact hh
  let v19 := v18+v18
  have hv19 : v19.toNat = 5980 := by
    have hh := alloc_add_exact hv18 hv18 (show 2990+2990 < 2^w by omega)
    exact hh
  let v20 := v19+v0
  have hv20 : v20.toNat = 5981 := by
    have hh := alloc_add_exact hv19 hv0 (show 5980+1 < 2^w by omega)
    exact hh
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := one (i:=71) t1 (e 1 (by decide)) rfl
  have t3 := add (i:=71) (a:=71) (b:=71) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=71) (a:=71) (b:=71) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=71) (a:=71) (b:=82) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := add (i:=71) (a:=71) (b:=71) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  have t7 := add (i:=71) (a:=71) (b:=82) t6 (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := add (i:=71) (a:=71) (b:=71) t7 (e 7 (by decide)) rfl (by decide) (by decide)
  have t9 := add (i:=71) (a:=71) (b:=82) t8 (e 8 (by decide)) rfl (by decide) (by decide)
  have t10 := add (i:=71) (a:=71) (b:=71) t9 (e 9 (by decide)) rfl (by decide) (by decide)
  have t11 := add (i:=71) (a:=71) (b:=71) t10 (e 10 (by decide)) rfl (by decide) (by decide)
  have t12 := add (i:=71) (a:=71) (b:=82) t11 (e 11 (by decide)) rfl (by decide) (by decide)
  have t13 := add (i:=71) (a:=71) (b:=71) t12 (e 12 (by decide)) rfl (by decide) (by decide)
  have t14 := add (i:=71) (a:=71) (b:=71) t13 (e 13 (by decide)) rfl (by decide) (by decide)
  have t15 := add (i:=71) (a:=71) (b:=82) t14 (e 14 (by decide)) rfl (by decide) (by decide)
  have t16 := add (i:=71) (a:=71) (b:=71) t15 (e 15 (by decide)) rfl (by decide) (by decide)
  have t17 := add (i:=71) (a:=71) (b:=82) t16 (e 16 (by decide)) rfl (by decide) (by decide)
  have t18 := add (i:=71) (a:=71) (b:=71) t17 (e 17 (by decide)) rfl (by decide) (by decide)
  have t19 := add (i:=71) (a:=71) (b:=82) t18 (e 18 (by decide)) rfl (by decide) (by decide)
  have t20 := add (i:=71) (a:=71) (b:=71) t19 (e 19 (by decide)) rfl (by decide) (by decide)
  have t21 := add (i:=71) (a:=71) (b:=71) t20 (e 20 (by decide)) rfl (by decide) (by decide)
  have t22 := add (i:=71) (a:=71) (b:=82) t21 (e 21 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t22,?_,?_,?_⟩
  · simpa [wr,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v10,v9,v8,v7,v6,v5,v4,v3,v2,v1,v0] using hv20
  · simpa [wr,v0] using hv0
  · intro i ha hb; simp [wr,ha,hb]

def literal2000000 : List Instr := [.one 82, .one 74, .add 74 74 74, .add 74 74 82, .add 74 74 74, .add 74 74 82, .add 74 74 74, .add 74 74 82, .add 74 74 74, .add 74 74 74, .add 74 74 82, .add 74 74 74, .add 74 74 74, .add 74 74 74, .add 74 74 74, .add 74 74 74, .add 74 74 82, .add 74 74 74, .add 74 74 74, .add 74 74 74, .add 74 74 82, .add 74 74 74, .add 74 74 74, .add 74 74 74, .add 74 74 74, .add 74 74 74, .add 74 74 74, .add 74 74 74]

theorem literal2000000_trace (hw : 0 < w) (room : 2000000 < 2^w)
    (e : ∀ i, i < 28 → P.getD (p+i) .reject = literal2000000.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 28 ⟨p+28,r,u⟩ ∧
      (u 74).toNat = 2000000 ∧ (u 82).toNat = 1 ∧
      ∀ i, i ≠ 74 → i ≠ 82 → u i = m i := by
  let v0 : BitVec w := 1
  have hv0 : v0.toNat = 1 := BitVec.toNat_one hw
  let v1 := v0+v0
  have hv1 : v1.toNat = 2 := by
    have hh := alloc_add_exact hv0 hv0 (show 1+1 < 2^w by omega)
    exact hh
  let v2 := v1+v0
  have hv2 : v2.toNat = 3 := by
    have hh := alloc_add_exact hv1 hv0 (show 2+1 < 2^w by omega)
    exact hh
  let v3 := v2+v2
  have hv3 : v3.toNat = 6 := by
    have hh := alloc_add_exact hv2 hv2 (show 3+3 < 2^w by omega)
    exact hh
  let v4 := v3+v0
  have hv4 : v4.toNat = 7 := by
    have hh := alloc_add_exact hv3 hv0 (show 6+1 < 2^w by omega)
    exact hh
  let v5 := v4+v4
  have hv5 : v5.toNat = 14 := by
    have hh := alloc_add_exact hv4 hv4 (show 7+7 < 2^w by omega)
    exact hh
  let v6 := v5+v0
  have hv6 : v6.toNat = 15 := by
    have hh := alloc_add_exact hv5 hv0 (show 14+1 < 2^w by omega)
    exact hh
  let v7 := v6+v6
  have hv7 : v7.toNat = 30 := by
    have hh := alloc_add_exact hv6 hv6 (show 15+15 < 2^w by omega)
    exact hh
  let v8 := v7+v7
  have hv8 : v8.toNat = 60 := by
    have hh := alloc_add_exact hv7 hv7 (show 30+30 < 2^w by omega)
    exact hh
  let v9 := v8+v0
  have hv9 : v9.toNat = 61 := by
    have hh := alloc_add_exact hv8 hv0 (show 60+1 < 2^w by omega)
    exact hh
  let v10 := v9+v9
  have hv10 : v10.toNat = 122 := by
    have hh := alloc_add_exact hv9 hv9 (show 61+61 < 2^w by omega)
    exact hh
  let v11 := v10+v10
  have hv11 : v11.toNat = 244 := by
    have hh := alloc_add_exact hv10 hv10 (show 122+122 < 2^w by omega)
    exact hh
  let v12 := v11+v11
  have hv12 : v12.toNat = 488 := by
    have hh := alloc_add_exact hv11 hv11 (show 244+244 < 2^w by omega)
    exact hh
  let v13 := v12+v12
  have hv13 : v13.toNat = 976 := by
    have hh := alloc_add_exact hv12 hv12 (show 488+488 < 2^w by omega)
    exact hh
  let v14 := v13+v13
  have hv14 : v14.toNat = 1952 := by
    have hh := alloc_add_exact hv13 hv13 (show 976+976 < 2^w by omega)
    exact hh
  let v15 := v14+v0
  have hv15 : v15.toNat = 1953 := by
    have hh := alloc_add_exact hv14 hv0 (show 1952+1 < 2^w by omega)
    exact hh
  let v16 := v15+v15
  have hv16 : v16.toNat = 3906 := by
    have hh := alloc_add_exact hv15 hv15 (show 1953+1953 < 2^w by omega)
    exact hh
  let v17 := v16+v16
  have hv17 : v17.toNat = 7812 := by
    have hh := alloc_add_exact hv16 hv16 (show 3906+3906 < 2^w by omega)
    exact hh
  let v18 := v17+v17
  have hv18 : v18.toNat = 15624 := by
    have hh := alloc_add_exact hv17 hv17 (show 7812+7812 < 2^w by omega)
    exact hh
  let v19 := v18+v0
  have hv19 : v19.toNat = 15625 := by
    have hh := alloc_add_exact hv18 hv0 (show 15624+1 < 2^w by omega)
    exact hh
  let v20 := v19+v19
  have hv20 : v20.toNat = 31250 := by
    have hh := alloc_add_exact hv19 hv19 (show 15625+15625 < 2^w by omega)
    exact hh
  let v21 := v20+v20
  have hv21 : v21.toNat = 62500 := by
    have hh := alloc_add_exact hv20 hv20 (show 31250+31250 < 2^w by omega)
    exact hh
  let v22 := v21+v21
  have hv22 : v22.toNat = 125000 := by
    have hh := alloc_add_exact hv21 hv21 (show 62500+62500 < 2^w by omega)
    exact hh
  let v23 := v22+v22
  have hv23 : v23.toNat = 250000 := by
    have hh := alloc_add_exact hv22 hv22 (show 125000+125000 < 2^w by omega)
    exact hh
  let v24 := v23+v23
  have hv24 : v24.toNat = 500000 := by
    have hh := alloc_add_exact hv23 hv23 (show 250000+250000 < 2^w by omega)
    exact hh
  let v25 := v24+v24
  have hv25 : v25.toNat = 1000000 := by
    have hh := alloc_add_exact hv24 hv24 (show 500000+500000 < 2^w by omega)
    exact hh
  let v26 := v25+v25
  have hv26 : v26.toNat = 2000000 := by
    have hh := alloc_add_exact hv25 hv25 (show 1000000+1000000 < 2^w by omega)
    exact hh
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := one (i:=74) t1 (e 1 (by decide)) rfl
  have t3 := add (i:=74) (a:=74) (b:=74) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=74) (a:=74) (b:=82) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=74) (a:=74) (b:=74) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := add (i:=74) (a:=74) (b:=82) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  have t7 := add (i:=74) (a:=74) (b:=74) t6 (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := add (i:=74) (a:=74) (b:=82) t7 (e 7 (by decide)) rfl (by decide) (by decide)
  have t9 := add (i:=74) (a:=74) (b:=74) t8 (e 8 (by decide)) rfl (by decide) (by decide)
  have t10 := add (i:=74) (a:=74) (b:=74) t9 (e 9 (by decide)) rfl (by decide) (by decide)
  have t11 := add (i:=74) (a:=74) (b:=82) t10 (e 10 (by decide)) rfl (by decide) (by decide)
  have t12 := add (i:=74) (a:=74) (b:=74) t11 (e 11 (by decide)) rfl (by decide) (by decide)
  have t13 := add (i:=74) (a:=74) (b:=74) t12 (e 12 (by decide)) rfl (by decide) (by decide)
  have t14 := add (i:=74) (a:=74) (b:=74) t13 (e 13 (by decide)) rfl (by decide) (by decide)
  have t15 := add (i:=74) (a:=74) (b:=74) t14 (e 14 (by decide)) rfl (by decide) (by decide)
  have t16 := add (i:=74) (a:=74) (b:=74) t15 (e 15 (by decide)) rfl (by decide) (by decide)
  have t17 := add (i:=74) (a:=74) (b:=82) t16 (e 16 (by decide)) rfl (by decide) (by decide)
  have t18 := add (i:=74) (a:=74) (b:=74) t17 (e 17 (by decide)) rfl (by decide) (by decide)
  have t19 := add (i:=74) (a:=74) (b:=74) t18 (e 18 (by decide)) rfl (by decide) (by decide)
  have t20 := add (i:=74) (a:=74) (b:=74) t19 (e 19 (by decide)) rfl (by decide) (by decide)
  have t21 := add (i:=74) (a:=74) (b:=82) t20 (e 20 (by decide)) rfl (by decide) (by decide)
  have t22 := add (i:=74) (a:=74) (b:=74) t21 (e 21 (by decide)) rfl (by decide) (by decide)
  have t23 := add (i:=74) (a:=74) (b:=74) t22 (e 22 (by decide)) rfl (by decide) (by decide)
  have t24 := add (i:=74) (a:=74) (b:=74) t23 (e 23 (by decide)) rfl (by decide) (by decide)
  have t25 := add (i:=74) (a:=74) (b:=74) t24 (e 24 (by decide)) rfl (by decide) (by decide)
  have t26 := add (i:=74) (a:=74) (b:=74) t25 (e 25 (by decide)) rfl (by decide) (by decide)
  have t27 := add (i:=74) (a:=74) (b:=74) t26 (e 26 (by decide)) rfl (by decide) (by decide)
  have t28 := add (i:=74) (a:=74) (b:=74) t27 (e 27 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t28,?_,?_,?_⟩
  · simpa [wr,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v10,v9,v8,v7,v6,v5,v4,v3,v2,v1,v0] using hv26
  · simpa [wr,v0] using hv0
  · intro i ha hb; simp [wr,ha,hb]


def frozenCore (n : Nat) := 487*n/1000
def frozenRadius (n : Nat) := 5981*frozenCore n/2000000

def dimensionTail : List Instr :=
  [.mul 69 69 126,.div 123 69 70,.sub 83 82 82,.add 84 123 83,
   .mul 71 71 123,.div 75 71 74]

theorem dimension_tail_trace {n : Nat}
    (hn : (m 126).toNat = n)
    (h487 : (m 69).toNat = 487) (h1000 : (m 70).toNat = 1000)
    (h5981 : (m 71).toNat = 5981) (h2000000 : (m 74).toNat = 2000000)
    (hone : (m 82).toNat = 1)
    (room : 2000000*(n+1) < 2^w)
    (e : ∀ i, i < 6 → P.getD (p+i) .reject = dimensionTail.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 6 ⟨p+6,r,u⟩ ∧
      (u 123).toNat = frozenCore n ∧ (u 84).toNat = frozenCore n ∧
      (u 75).toNat = frozenRadius n ∧
      (∀ i, i ≠ 69 → i ≠ 71 → i ≠ 75 → i ≠ 83 → i ≠ 84 → i ≠ 123 → u i = m i) := by
  have hnum : (m 69*m 126).toNat = 487*n := by
    rw [BitVec.toNat_mul,h487,hn,Nat.mod_eq_of_lt (by omega)]
  let C := m 69*m 126/m 70
  have hc : C.toNat = frozenCore n := by
    unfold C frozenCore
    rw [BitVec.toNat_udiv,hnum,h1000]
  have hle : frozenCore n ≤ n := by
    unfold frozenCore
    have h : 487*n < (n+1)*1000 := by omega
    have hh := (Nat.div_lt_iff_lt_mul (by decide : 0 < 1000)).mpr h
    omega
  have hradnum : (m 71*C).toNat = 5981*frozenCore n := by
    rw [BitVec.toNat_mul,h5981,hc,Nat.mod_eq_of_lt (by omega)]
  have hrad : (m 71*C/m 74).toNat = frozenRadius n := by
    unfold frozenRadius
    rw [BitVec.toNat_udiv,hradnum,h2000000]
  have t0 := beginTrace P ρ p r m
  have t1 := mul (i:=69) (a:=69) (b:=126) t0 (e 0 (by decide)) rfl (by decide) (by decide)
  have t2 := prep_div (i:=123) (a:=69) (b:=70) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := sub (i:=83) (a:=82) (b:=82) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=84) (a:=123) (b:=83) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := mul (i:=71) (a:=71) (b:=123) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := prep_div (i:=75) (a:=71) (b:=74) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t6,?_,?_,?_,?_⟩
  · simpa [wr,C] using hc
  · simpa [wr,C] using hc
  · simpa [wr,C] using hrad
  · intro i a b c d e' f; simp [wr,a,b,c,d,e',f]

/-- The full arithmetic request from the sealed dimension, with exact
    constant construction charged. All writes are to the listed scratch
    registers and the two dimension words; high memory is preserved. -/
theorem core_dimensions_trace {n : Nat}
    (hn : (m 126).toNat = n) (hw : 0 < w) (room : 2000000*(n+1) < 2^w)
    (e1 : ∀ i, i < 16 → P.getD (p+0+i) .reject = literal487.getD i .reject)
    (e2 : ∀ i, i < 16 → P.getD (p+16+i) .reject = literal1000.getD i .reject)
    (e3 : ∀ i, i < 22 → P.getD (p+32+i) .reject = literal5981.getD i .reject)
    (e4 : ∀ i, i < 28 → P.getD (p+54+i) .reject = literal2000000.getD i .reject)
    (et : ∀ i, i < 6 → P.getD (p+82+i) .reject = dimensionTail.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 88 ⟨p+88,r,u⟩ ∧
      (u 123).toNat = frozenCore n ∧ (u 84).toNat = frozenCore n ∧
      (u 75).toNat = frozenRadius n ∧
      (∀ i, i ≠ 69 → i ≠ 70 → i ≠ 71 → i ≠ 74 → i ≠ 75 →
        i ≠ 82 → i ≠ 83 → i ≠ 84 → i ≠ 123 → u i = m i) := by
  obtain ⟨u1,t1,c487,o1,f1⟩ := literal487_trace (p:=p+0) hw (by omega) e1 ρ r
  obtain ⟨u2,t2,c1000,o2,f2⟩ := literal1000_trace (m:=u1) (p:=p+16) hw (by omega) e2 ρ r
  obtain ⟨u3,t3,c5981,o3,f3⟩ := literal5981_trace (m:=u2) (p:=p+32) hw (by omega) e3 ρ r
  obtain ⟨u4,t4,c2000000,o4,f4⟩ := literal2000000_trace (m:=u3) (p:=p+54) hw (by omega) e4 ρ r
  have hc487 : (u4 69).toNat = 487 := by rw [f4 69 (by decide) (by decide),f3 69 (by decide) (by decide),f2 69 (by decide) (by decide)]; exact c487
  have hc1000 : (u4 70).toNat = 1000 := by rw [f4 70 (by decide) (by decide),f3 70 (by decide) (by decide)]; exact c1000
  have hc5981 : (u4 71).toNat = 5981 := by rw [f4 71 (by decide) (by decide)]; exact c5981
  have hn4 : (u4 126).toNat = n := by
    rw [f4 126 (by decide) (by decide),f3 126 (by decide) (by decide),f2 126 (by decide) (by decide),f1 126 (by decide) (by decide)]
    exact hn
  obtain ⟨u,tt,ca,cb,cr,fr⟩ :=
    dimension_tail_trace hn4 hc487 hc1000 hc5981 c2000000 o4 room et ρ r
  refine ⟨u,?_,ca,cb,cr,?_⟩
  · exact (((t1.join t2).join t3).join t4).join tt
  · intro i a b c d e' f g h j
    rw [fr i a c e' g h j,f4 i d f,f3 i c f,f2 i b f,f1 i a f]

#print axioms prep_div
#print axioms literal487_trace
#print axioms literal1000_trace
#print axioms literal5981_trace
#print axioms literal2000000_trace
#print axioms dimension_tail_trace
#print axioms core_dimensions_trace
end Stage51.Composition
