import Arena51

/-! Exact ordinary-support routing. The input counts are the distinct
ordinary sums, not the lifted counts. All instructions use scratch
69..78,82,83; no store or draw occurs. Alias jumps to a fixed PC. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
variable {w p : Nat} {P : List Instr} {m : Mem w}

def repetitions (d s : Nat) := (2^d-1)/s+1

def directCriterion (n d s : Nat) : Prop :=
  s*2^((n+1)/2-d) ≤ 2^Stage49.Randomness.digits n

instance (n d s : Nat) : Decidable (directCriterion n d s) := by
  unfold directCriterion
  infer_instance

theorem repetitions_spec {d s k : Nat} (hs : 0 < s) :
    repetitions d s ≤ k ↔ 2^d ≤ s*k := by
  have hp : 0 < 2^d := Nat.pow_pos (by decide)
  unfold repetitions
  rw [show (2^d-1)/s+1 ≤ k ↔ (2^d-1)/s < k by omega,
    Nat.div_lt_iff_lt_mul hs, Nat.mul_comm k s]
  omega

theorem route_dims {n : Nat} (hn : 1024 ≤ n) :
    Stage49.RAM.middle n ≤ (n+1)/2 ∧
    Stage49.Randomness.digits n ≤ (n+1)/2 := by
  unfold Stage49.RAM.middle Stage49.Randomness.digits
  omega

theorem alias_repetitions {n d s : Nat} (hs : 0 < s)
    (hd : d ≤ (n+1)/2) (hD : Stage49.Randomness.digits n ≤ (n+1)/2)
    (ha : ¬directCriterion n d s) :
    repetitions d s ≤ 2^((n+1)/2-Stage49.Randomness.digits n) := by
  let h := (n+1)/2
  let D := Stage49.Randomness.digits n
  have e1 : 2^D*2^(h-D) = 2^h := by rw [←Nat.pow_add,show D+(h-D)=h by omega]
  have e2 : 2^d*2^(h-d) = 2^h := by rw [←Nat.pow_add,show d+(h-d)=h by omega]
  have hp : 0 < 2^(h-D) := Nat.pow_pos (by decide)
  have ht : 2^D < s*2^(h-d) := Nat.lt_of_not_ge ha
  have ht' := Nat.mul_lt_mul_of_pos_right ht hp
  rw [e1,←e2] at ht'
  have perm (a b c : Nat) : a*b*c = (a*c)*b := by ac_rfl
  rw [perm] at ht'
  have hc : 2^d < s*2^(h-D) := by
    apply Nat.lt_of_not_ge
    intro hb
    have he := Nat.mul_le_mul_right (2^(h-d)) hb
    omega
  exact (repetitions_spec hs).mpr (Nat.le_of_lt hc)

/-- Deduplication and the exact finite support specification imply that
    each count is nonzero and at most 2^d, with no dependence on padding. -/
theorem support_count_bound (f : Nat → Nat) (d B : Nat) (l : List Nat)
    (nd : l.Nodup)
    (spec : ∀ v, v ∈ l ↔ ∃ i, i < 2^d ∧ B+maskSum f d i = v) :
    0 < l.length ∧ l.length ≤ 2^d := by
  have mem : B+maskSum f d 0 ∈ l := (spec _).mpr ⟨0,Nat.pow_pos (by decide),rfl⟩
  constructor
  · cases l with
    | nil => simp at mem
    | cons a l => simp
  · let all := (List.range (2^d)).map (fun i => B+maskSum f d i)
    have hsub : l ⊆ all := by
      intro v hv
      obtain ⟨i,hi,he⟩ := (spec v).mp hv
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,he⟩
    have hlen := nd.length_le_of_subset hsub
    simpa [all] using hlen

def routeMax (p : Nat) : List Instr :=
  [.one 82,.sub 83 82 82,.blt 99 102 (p+5),.add 74 99 83,
    .blt 83 82 (p+6),.add 74 102 83]

theorem route_max_trace (hw : 0 < w)
    (e : ∀ i, i < 6 → P.getD (p+i) .reject = (routeMax p).getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ k ≤ 5, ∃ u, Traced P ρ ⟨p,r,m⟩ k ⟨p+6,r,u⟩ ∧
      (u 74).toNat = max (m 99).toNat (m 102).toNat ∧
      (u 82).toNat = 1 ∧
      (∀ i, i ≠ 74 → i ≠ 82 → i ≠ 83 → u i = m i) := by
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := sub (i:=83) (a:=82) (b:=82) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  let v := wr (wr m 82 1) 83 0
  have t2' : Traced P ρ ⟨p,r,m⟩ 2 ⟨p+2,r,v⟩ := by simpa [v,wr] using t2
  have a : v 99 = m 99 := by simp [v,wr]
  have b : v 102 = m 102 := by simp [v,wr]
  have h0 : v 83 = 0 := by simp [v,wr]
  have h1 : v 82 = 1 := by simp [v,wr]
  have oneNat : (1:BitVec w).toNat = 1 := BitVec.toNat_one hw
  have t3 := branch (a:=99) (b:=102) (i:=p+5) t2' (e 2 (by decide)) (by decide) (by decide)
  by_cases hl : (m 99).toNat < (m 102).toNat
  · have hb : v 99 < v 102 := by rw [a,b,BitVec.lt_def]; exact hl
    rw [ite_eq_left hb] at t3
    have t4 := add (i:=74) (a:=102) (b:=83) t3 (e 5 (by decide)) rfl (by decide) (by decide)
    let u := wr v 74 (v 102+v 83)
    refine ⟨4,by decide,u,?_,?_,?_,?_⟩
    · simpa only [show p+5+1=p+6 by omega] using t4
    · simp [u,wr,a,b,h0,Nat.max_eq_right (Nat.le_of_lt hl)]
    · simp [u,v,wr,hw,oneNat]
    · intro i h74 h82 h83; simp [u,v,wr,h74,h82,h83]
  · have hb : ¬ v 99 < v 102 := by rw [a,b,BitVec.lt_def]; exact hl
    rw [ite_eq_right hb] at t3
    have t4 := add (i:=74) (a:=99) (b:=83) t3 (e 3 (by decide)) rfl (by decide) (by decide)
    let u := wr v 74 (v 99+v 83)
    have t4' : Traced P ρ ⟨p,r,m⟩ 4 ⟨p+4,r,u⟩ := t4
    have t5 := branch (a:=83) (b:=82) (i:=p+6) t4' (e 4 (by decide)) (by decide) (by decide)
    have hlt : u 83 < u 82 := by
      rw [BitVec.lt_def]
      have uz : u 83 = 0 := by simp [u,v,wr]
      have uo : u 82 = 1 := by simp [u,v,wr]
      rw [uz,uo,oneNat]
      simp
    rw [ite_eq_left hlt] at t5
    refine ⟨5,by decide,u,t5,?_,?_,?_⟩
    · simp [u,wr,a,b,h0,Nat.max_eq_left (by omega : (m 102).toNat ≤ (m 99).toNat)]
    · simp [u,v,wr,hw,oneNat]
    · intro i h74 h82 h83; simp [u,v,wr,h74,h82,h83]

def routeNumerator : List Instr := [.one 82, .one 70, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 82, .add 70 70 70, .add 70 70 70]

theorem routeNumerator_trace (hw : 0 < w) (room : 487148 < 2^w)
    (e : ∀ i, i < 32 → P.getD (p+i) .reject = routeNumerator.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 32 ⟨p+32,r,u⟩ ∧
      (u 70).toNat = 487148 ∧ (u 82).toNat = 1 ∧
      (∀ i, i ≠ 70 → i ≠ 82 → u i = m i) := by
  let v0 : BitVec w := 1
  have h0 : v0.toNat = 1 := BitVec.toNat_one hw
  let v1 := v0+v0
  have h1 : v1.toNat = 2 := alloc_add_exact h0 h0 (by omega)
  let v2 := v1+v0
  have h2 : v2.toNat = 3 := alloc_add_exact h1 h0 (by omega)
  let v3 := v2+v2
  have h3 : v3.toNat = 6 := alloc_add_exact h2 h2 (by omega)
  let v4 := v3+v0
  have h4 : v4.toNat = 7 := alloc_add_exact h3 h0 (by omega)
  let v5 := v4+v4
  have h5 : v5.toNat = 14 := alloc_add_exact h4 h4 (by omega)
  let v6 := v5+v5
  have h6 : v6.toNat = 28 := alloc_add_exact h5 h5 (by omega)
  let v7 := v6+v0
  have h7 : v7.toNat = 29 := alloc_add_exact h6 h0 (by omega)
  let v8 := v7+v7
  have h8 : v8.toNat = 58 := alloc_add_exact h7 h7 (by omega)
  let v9 := v8+v0
  have h9 : v9.toNat = 59 := alloc_add_exact h8 h0 (by omega)
  let v10 := v9+v9
  have h10 : v10.toNat = 118 := alloc_add_exact h9 h9 (by omega)
  let v11 := v10+v10
  have h11 : v11.toNat = 236 := alloc_add_exact h10 h10 (by omega)
  let v12 := v11+v0
  have h12 : v12.toNat = 237 := alloc_add_exact h11 h0 (by omega)
  let v13 := v12+v12
  have h13 : v13.toNat = 474 := alloc_add_exact h12 h12 (by omega)
  let v14 := v13+v0
  have h14 : v14.toNat = 475 := alloc_add_exact h13 h0 (by omega)
  let v15 := v14+v14
  have h15 : v15.toNat = 950 := alloc_add_exact h14 h14 (by omega)
  let v16 := v15+v0
  have h16 : v16.toNat = 951 := alloc_add_exact h15 h0 (by omega)
  let v17 := v16+v16
  have h17 : v17.toNat = 1902 := alloc_add_exact h16 h16 (by omega)
  let v18 := v17+v17
  have h18 : v18.toNat = 3804 := alloc_add_exact h17 h17 (by omega)
  let v19 := v18+v0
  have h19 : v19.toNat = 3805 := alloc_add_exact h18 h0 (by omega)
  let v20 := v19+v19
  have h20 : v20.toNat = 7610 := alloc_add_exact h19 h19 (by omega)
  let v21 := v20+v0
  have h21 : v21.toNat = 7611 := alloc_add_exact h20 h0 (by omega)
  let v22 := v21+v21
  have h22 : v22.toNat = 15222 := alloc_add_exact h21 h21 (by omega)
  let v23 := v22+v0
  have h23 : v23.toNat = 15223 := alloc_add_exact h22 h0 (by omega)
  let v24 := v23+v23
  have h24 : v24.toNat = 30446 := alloc_add_exact h23 h23 (by omega)
  let v25 := v24+v24
  have h25 : v25.toNat = 60892 := alloc_add_exact h24 h24 (by omega)
  let v26 := v25+v0
  have h26 : v26.toNat = 60893 := alloc_add_exact h25 h0 (by omega)
  let v27 := v26+v26
  have h27 : v27.toNat = 121786 := alloc_add_exact h26 h26 (by omega)
  let v28 := v27+v0
  have h28 : v28.toNat = 121787 := alloc_add_exact h27 h0 (by omega)
  let v29 := v28+v28
  have h29 : v29.toNat = 243574 := alloc_add_exact h28 h28 (by omega)
  let v30 := v29+v29
  have h30 : v30.toNat = 487148 := alloc_add_exact h29 h29 (by omega)
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := one (i:=70) t1 (e 1 (by decide)) rfl
  have t3 := add (i:=70) (a:=70) (b:=70) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=70) (a:=70) (b:=82) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=70) (a:=70) (b:=70) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := add (i:=70) (a:=70) (b:=82) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  have t7 := add (i:=70) (a:=70) (b:=70) t6 (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := add (i:=70) (a:=70) (b:=70) t7 (e 7 (by decide)) rfl (by decide) (by decide)
  have t9 := add (i:=70) (a:=70) (b:=82) t8 (e 8 (by decide)) rfl (by decide) (by decide)
  have t10 := add (i:=70) (a:=70) (b:=70) t9 (e 9 (by decide)) rfl (by decide) (by decide)
  have t11 := add (i:=70) (a:=70) (b:=82) t10 (e 10 (by decide)) rfl (by decide) (by decide)
  have t12 := add (i:=70) (a:=70) (b:=70) t11 (e 11 (by decide)) rfl (by decide) (by decide)
  have t13 := add (i:=70) (a:=70) (b:=70) t12 (e 12 (by decide)) rfl (by decide) (by decide)
  have t14 := add (i:=70) (a:=70) (b:=82) t13 (e 13 (by decide)) rfl (by decide) (by decide)
  have t15 := add (i:=70) (a:=70) (b:=70) t14 (e 14 (by decide)) rfl (by decide) (by decide)
  have t16 := add (i:=70) (a:=70) (b:=82) t15 (e 15 (by decide)) rfl (by decide) (by decide)
  have t17 := add (i:=70) (a:=70) (b:=70) t16 (e 16 (by decide)) rfl (by decide) (by decide)
  have t18 := add (i:=70) (a:=70) (b:=82) t17 (e 17 (by decide)) rfl (by decide) (by decide)
  have t19 := add (i:=70) (a:=70) (b:=70) t18 (e 18 (by decide)) rfl (by decide) (by decide)
  have t20 := add (i:=70) (a:=70) (b:=70) t19 (e 19 (by decide)) rfl (by decide) (by decide)
  have t21 := add (i:=70) (a:=70) (b:=82) t20 (e 20 (by decide)) rfl (by decide) (by decide)
  have t22 := add (i:=70) (a:=70) (b:=70) t21 (e 21 (by decide)) rfl (by decide) (by decide)
  have t23 := add (i:=70) (a:=70) (b:=82) t22 (e 22 (by decide)) rfl (by decide) (by decide)
  have t24 := add (i:=70) (a:=70) (b:=70) t23 (e 23 (by decide)) rfl (by decide) (by decide)
  have t25 := add (i:=70) (a:=70) (b:=82) t24 (e 24 (by decide)) rfl (by decide) (by decide)
  have t26 := add (i:=70) (a:=70) (b:=70) t25 (e 25 (by decide)) rfl (by decide) (by decide)
  have t27 := add (i:=70) (a:=70) (b:=70) t26 (e 26 (by decide)) rfl (by decide) (by decide)
  have t28 := add (i:=70) (a:=70) (b:=82) t27 (e 27 (by decide)) rfl (by decide) (by decide)
  have t29 := add (i:=70) (a:=70) (b:=70) t28 (e 28 (by decide)) rfl (by decide) (by decide)
  have t30 := add (i:=70) (a:=70) (b:=82) t29 (e 29 (by decide)) rfl (by decide) (by decide)
  have t31 := add (i:=70) (a:=70) (b:=70) t30 (e 30 (by decide)) rfl (by decide) (by decide)
  have t32 := add (i:=70) (a:=70) (b:=70) t31 (e 31 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t32,?_,?_,?_⟩
  · simpa [wr,v30,v29,v28,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v10,v9,v8,v7,v6,v5,v4,v3,v2,v1,v0] using h30
  · simpa [wr,v0] using h0
  · intro i h1 h2; simp [wr,h1,h2]

def routeDenominator : List Instr := [.one 82, .one 71, .add 71 71 71, .add 71 71 82, .add 71 71 71, .add 71 71 82, .add 71 71 71, .add 71 71 82, .add 71 71 71, .add 71 71 71, .add 71 71 82, .add 71 71 71, .add 71 71 71, .add 71 71 71, .add 71 71 71, .add 71 71 71, .add 71 71 82, .add 71 71 71, .add 71 71 71, .add 71 71 71, .add 71 71 82, .add 71 71 71, .add 71 71 71, .add 71 71 71, .add 71 71 71, .add 71 71 71, .add 71 71 71]

theorem routeDenominator_trace (hw : 0 < w) (room : 1000000 < 2^w)
    (e : ∀ i, i < 27 → P.getD (p+i) .reject = routeDenominator.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 27 ⟨p+27,r,u⟩ ∧
      (u 71).toNat = 1000000 ∧ (u 82).toNat = 1 ∧
      (∀ i, i ≠ 71 → i ≠ 82 → u i = m i) := by
  let v0 : BitVec w := 1
  have h0 : v0.toNat = 1 := BitVec.toNat_one hw
  let v1 := v0+v0
  have h1 : v1.toNat = 2 := alloc_add_exact h0 h0 (by omega)
  let v2 := v1+v0
  have h2 : v2.toNat = 3 := alloc_add_exact h1 h0 (by omega)
  let v3 := v2+v2
  have h3 : v3.toNat = 6 := alloc_add_exact h2 h2 (by omega)
  let v4 := v3+v0
  have h4 : v4.toNat = 7 := alloc_add_exact h3 h0 (by omega)
  let v5 := v4+v4
  have h5 : v5.toNat = 14 := alloc_add_exact h4 h4 (by omega)
  let v6 := v5+v0
  have h6 : v6.toNat = 15 := alloc_add_exact h5 h0 (by omega)
  let v7 := v6+v6
  have h7 : v7.toNat = 30 := alloc_add_exact h6 h6 (by omega)
  let v8 := v7+v7
  have h8 : v8.toNat = 60 := alloc_add_exact h7 h7 (by omega)
  let v9 := v8+v0
  have h9 : v9.toNat = 61 := alloc_add_exact h8 h0 (by omega)
  let v10 := v9+v9
  have h10 : v10.toNat = 122 := alloc_add_exact h9 h9 (by omega)
  let v11 := v10+v10
  have h11 : v11.toNat = 244 := alloc_add_exact h10 h10 (by omega)
  let v12 := v11+v11
  have h12 : v12.toNat = 488 := alloc_add_exact h11 h11 (by omega)
  let v13 := v12+v12
  have h13 : v13.toNat = 976 := alloc_add_exact h12 h12 (by omega)
  let v14 := v13+v13
  have h14 : v14.toNat = 1952 := alloc_add_exact h13 h13 (by omega)
  let v15 := v14+v0
  have h15 : v15.toNat = 1953 := alloc_add_exact h14 h0 (by omega)
  let v16 := v15+v15
  have h16 : v16.toNat = 3906 := alloc_add_exact h15 h15 (by omega)
  let v17 := v16+v16
  have h17 : v17.toNat = 7812 := alloc_add_exact h16 h16 (by omega)
  let v18 := v17+v17
  have h18 : v18.toNat = 15624 := alloc_add_exact h17 h17 (by omega)
  let v19 := v18+v0
  have h19 : v19.toNat = 15625 := alloc_add_exact h18 h0 (by omega)
  let v20 := v19+v19
  have h20 : v20.toNat = 31250 := alloc_add_exact h19 h19 (by omega)
  let v21 := v20+v20
  have h21 : v21.toNat = 62500 := alloc_add_exact h20 h20 (by omega)
  let v22 := v21+v21
  have h22 : v22.toNat = 125000 := alloc_add_exact h21 h21 (by omega)
  let v23 := v22+v22
  have h23 : v23.toNat = 250000 := alloc_add_exact h22 h22 (by omega)
  let v24 := v23+v23
  have h24 : v24.toNat = 500000 := alloc_add_exact h23 h23 (by omega)
  let v25 := v24+v24
  have h25 : v25.toNat = 1000000 := alloc_add_exact h24 h24 (by omega)
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := one (i:=71) t1 (e 1 (by decide)) rfl
  have t3 := add (i:=71) (a:=71) (b:=71) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=71) (a:=71) (b:=82) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=71) (a:=71) (b:=71) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := add (i:=71) (a:=71) (b:=82) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  have t7 := add (i:=71) (a:=71) (b:=71) t6 (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := add (i:=71) (a:=71) (b:=82) t7 (e 7 (by decide)) rfl (by decide) (by decide)
  have t9 := add (i:=71) (a:=71) (b:=71) t8 (e 8 (by decide)) rfl (by decide) (by decide)
  have t10 := add (i:=71) (a:=71) (b:=71) t9 (e 9 (by decide)) rfl (by decide) (by decide)
  have t11 := add (i:=71) (a:=71) (b:=82) t10 (e 10 (by decide)) rfl (by decide) (by decide)
  have t12 := add (i:=71) (a:=71) (b:=71) t11 (e 11 (by decide)) rfl (by decide) (by decide)
  have t13 := add (i:=71) (a:=71) (b:=71) t12 (e 12 (by decide)) rfl (by decide) (by decide)
  have t14 := add (i:=71) (a:=71) (b:=71) t13 (e 13 (by decide)) rfl (by decide) (by decide)
  have t15 := add (i:=71) (a:=71) (b:=71) t14 (e 14 (by decide)) rfl (by decide) (by decide)
  have t16 := add (i:=71) (a:=71) (b:=71) t15 (e 15 (by decide)) rfl (by decide) (by decide)
  have t17 := add (i:=71) (a:=71) (b:=82) t16 (e 16 (by decide)) rfl (by decide) (by decide)
  have t18 := add (i:=71) (a:=71) (b:=71) t17 (e 17 (by decide)) rfl (by decide) (by decide)
  have t19 := add (i:=71) (a:=71) (b:=71) t18 (e 18 (by decide)) rfl (by decide) (by decide)
  have t20 := add (i:=71) (a:=71) (b:=71) t19 (e 19 (by decide)) rfl (by decide) (by decide)
  have t21 := add (i:=71) (a:=71) (b:=82) t20 (e 20 (by decide)) rfl (by decide) (by decide)
  have t22 := add (i:=71) (a:=71) (b:=71) t21 (e 21 (by decide)) rfl (by decide) (by decide)
  have t23 := add (i:=71) (a:=71) (b:=71) t22 (e 22 (by decide)) rfl (by decide) (by decide)
  have t24 := add (i:=71) (a:=71) (b:=71) t23 (e 23 (by decide)) rfl (by decide) (by decide)
  have t25 := add (i:=71) (a:=71) (b:=71) t24 (e 24 (by decide)) rfl (by decide) (by decide)
  have t26 := add (i:=71) (a:=71) (b:=71) t25 (e 25 (by decide)) rfl (by decide) (by decide)
  have t27 := add (i:=71) (a:=71) (b:=71) t26 (e 26 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t27,?_,?_,?_⟩
  · simpa [wr,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v10,v9,v8,v7,v6,v5,v4,v3,v2,v1,v0] using h25
  · simpa [wr,v0] using h0
  · intro i h1 h2; simp [wr,h1,h2]

theorem route_mul_exact {a b : Nat} {x y : BitVec w}
    (hx : x.toNat = a) (hy : y.toNat = b) (room : a*b < 2^w) :
    (x*y).toNat = a*b := by rw [BitVec.toNat_mul,hx,hy,Nat.mod_eq_of_lt room]

theorem route_sub_exact {a b : Nat} {x y : BitVec w}
    (hx : x.toNat = a) (hy : y.toNat = b) (h : b ≤ a) :
    (x-y).toNat = a-b := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,hx,hy]; exact h),hx,hy]

theorem route_div_exact {a b : Nat} {x y : BitVec w}
    (hx : x.toNat = a) (hy : y.toNat = b) :
    (x/y).toNat = a/b := by rw [BitVec.toNat_udiv,hx,hy]

theorem route_shift_exact {a b : Nat} {x y : BitVec w}
    (hx : x.toNat = a) (hy : y.toNat = b) (room : a*2^b < 2^w) :
    (x <<< y).toNat = a*2^b := by
  change (x <<< y.toNat).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,hx,hy,Nat.mod_eq_of_lt room]

def routeTail (p aliasPC : Nat) : List Instr :=
  [.add 69 82 82,.mul 72 70 126,.add 73 72 71,.sub 73 73 82,.div 73 73 71,
    .add 75 126 82,.div 75 75 69,.sub 75 75 123,.shl 76 74 75,.shl 78 82 73,
    .shl 77 82 123,.sub 77 77 82,.div 77 77 74,.add 77 77 82,.blt 78 76 aliasPC]

def routeCode (p aliasPC : Nat) : List Instr :=
  routeMax p ++ routeNumerator ++ routeDenominator ++ routeTail (p+65) aliasPC

theorem routeCode_length (p aliasPC : Nat) : (routeCode p aliasPC).length = 80 := rfl

theorem route_scalar_room {n b : Nat} (hn : 1024 ≤ n) :
    1000000*(n+1) < 2^wordLength n b ∧
      2^((n+1)/2) < 2^wordLength n b := by
  have hpow : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have hm := Nat.mul_le_mul (show 1000000 ≤ 2^20 by decide) hpow
  rw [←Nat.pow_add] at hm
  exact ⟨Nat.lt_of_le_of_lt hm (Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)),
    Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)⟩

/-- Keep large coefficients out of Presburger-generated trace proof terms. -/
theorem route_digit_bounds {n w : Nat} (cap : 1000000*(n+1) < 2^w) :
    2 < 2^w ∧ 487148*n < 2^w ∧ 487148*n+1000000 < 2^w ∧
    1 ≤ 487148*n+1000000 := by
  have hn : 1 ≤ n+1 := Nat.succ_pos n
  have hc : 1000000 ≤ 1000000*(n+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 1000000 hn
  have hb : 487148*n ≤ 1000000*n := Nat.mul_le_mul_right n (by decide)
  have ha : 487148*n+1000000 ≤ 1000000*(n+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right hb _
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans (by decide : 2 ≤ 1000000) hc) cap,
    Nat.lt_of_le_of_lt (Nat.le_trans hb (by rw [Nat.mul_succ]; exact Nat.le_add_right _ _)) cap,
    Nat.lt_of_le_of_lt ha cap,
    Nat.le_trans (by decide : 1 ≤ 1000000) (Nat.le_add_left _ _)⟩

theorem route_constant_bounds {n w : Nat} (cap : 1000000*(n+1) < 2^w) :
    0 < w ∧ 487148 < 2^w ∧ 1000000 < 2^w := by
  have hc : 1000000 ≤ 1000000*(n+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 1000000 (Nat.succ_pos n)
  have c := Nat.lt_of_le_of_lt hc cap
  have hw : 0 < w := by
    cases w with
    | zero => exact False.elim ((by decide : ¬1000000 < 2^0) c)
    | succ w => exact Nat.succ_pos _
  exact ⟨hw,Nat.lt_trans (by decide : 487148 < 1000000) c,c⟩

/-- Independently elaborated 5-step block; only the stated scratch cells may change. -/
theorem route_digits_chunk {n aliasPC : Nat}
    (hn : (m 126).toNat = n) (h70 : (m 70).toNat = 487148)
    (h71 : (m 71).toNat = 1000000) (h82 : (m 82).toNat = 1)
    (cap : 1000000*(n+1) < 2^w)
    (e : ∀ i, i < 15 → P.getD (p+i) .reject = (routeTail p aliasPC).getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+0,r,m⟩ 5 ⟨p+5,r,u⟩ ∧
      (u 69).toNat = 2 ∧
      (u 73).toNat = Stage49.Randomness.digits n ∧
      (∀ i, i ≠ 69 → i ≠ 72 → i ≠ 73 → u i = m i) := by
  obtain ⟨h2,hprod,hsum,hsub⟩ := route_digit_bounds cap
  have t0 := beginTrace P ρ (p+0) r m
  let v1 := (m 82) + (m 82)
  have hv1 : v1.toNat = 2 := alloc_add_exact h82 h82 h2
  have t1 := add (i:=69) (a:=82) (b:=82) t0 (e 0 (by decide)) rfl (by decide) (by decide)
  let v2 := (m 70) * (m 126)
  have hv2 : v2.toNat = 487148*n := route_mul_exact h70 hn hprod
  have t2 := mul (i:=72) (a:=70) (b:=126) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  let v3 := (v2) + (m 71)
  have hv3 : v3.toNat = 487148*n+1000000 := alloc_add_exact hv2 h71 hsum
  have t3 := add (i:=73) (a:=72) (b:=71) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  let v4 := (v3) - (m 82)
  have hv4 : v4.toNat = 487148*n+1000000-1 := route_sub_exact hv3 h82 hsub
  have t4 := sub (i:=73) (a:=73) (b:=82) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  let v5 := (v4) / (m 71)
  have hv5 : v5.toNat = Stage49.Randomness.digits n := by
    rw [route_div_exact hv4 h71]
    unfold Stage49.Randomness.digits
    rw [Nat.add_sub_assoc (by decide : 1 ≤ 1000000)] <;> rfl
  have t5 := prep_div (i:=73) (a:=73) (b:=71) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  let u := wr (wr (wr (wr (wr (m) 69 v1) 72 v2) 73 v3) 73 v4) 73 v5
  refine ⟨u,t5,?_,?_,?_⟩
  · simpa [u,wr] using hv1
  · simpa [u,wr] using hv5
  · intro i h69 h72 h73; simp [u,wr,h69,h72,h73]

/-- Independently elaborated 3-step block; only the stated scratch cells may change. -/
theorem route_half_chunk {n d aliasPC : Nat}
    (hn : (m 126).toNat = n) (hd : (m 123).toNat = d)
    (h69 : (m 69).toNat = 2) (h82 : (m 82).toNat = 1)
    (hdh : d ≤ (n+1)/2) (cap : n+1 < 2^w)
    (e : ∀ i, i < 15 → P.getD (p+i) .reject = (routeTail p aliasPC).getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+5,r,m⟩ 3 ⟨p+8,r,u⟩ ∧
      (u 75).toNat = (n+1)/2-d ∧
      (∀ i, i ≠ 75 → u i = m i) := by
  have t0 := beginTrace P ρ (p+5) r m
  let v1 := (m 126) + (m 82)
  have hv1 : v1.toNat = n+1 := alloc_add_exact hn h82 cap
  have t1 := add (i:=75) (a:=126) (b:=82) t0 (e 5 (by decide)) rfl (by decide) (by decide)
  let v2 := (v1) / (m 69)
  have hv2 : v2.toNat = (n+1)/2 := route_div_exact hv1 h69
  have t2 := prep_div (i:=75) (a:=75) (b:=69) t1 (e 6 (by decide)) rfl (by decide) (by decide)
  let v3 := (v2) - (m 123)
  have hv3 : v3.toNat = (n+1)/2-d := route_sub_exact hv2 hd hdh
  have t3 := sub (i:=75) (a:=75) (b:=123) t2 (e 7 (by decide)) rfl (by decide) (by decide)
  let u := wr (wr (wr (m) 75 v1) 75 v2) 75 v3
  refine ⟨u,t3,?_,?_⟩
  · simpa [u,wr] using hv3
  · intro i h75; simp [u,wr,h75]

/-- Independently elaborated 2-step block; only the stated scratch cells may change. -/
theorem route_compare_chunk {n d s aliasPC : Nat}
    (hm : (m 74).toNat = s) (hh : (m 75).toNat = (n+1)/2-d)
    (hD : (m 73).toNat = Stage49.Randomness.digits n) (h82 : (m 82).toNat = 1)
    (room1 : s*2^((n+1)/2-d) < 2^w) (room2 : 1*2^Stage49.Randomness.digits n < 2^w)
    (e : ∀ i, i < 15 → P.getD (p+i) .reject = (routeTail p aliasPC).getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+8,r,m⟩ 2 ⟨p+10,r,u⟩ ∧
      (u 76).toNat = s*2^((n+1)/2-d) ∧
      (u 78).toNat = 2^Stage49.Randomness.digits n ∧
      (∀ i, i ≠ 76 → i ≠ 78 → u i = m i) := by
  have t0 := beginTrace P ρ (p+8) r m
  let v1 := (m 74) <<< (m 75)
  have hv1 : v1.toNat = s*2^((n+1)/2-d) := route_shift_exact hm hh room1
  have t1 := alloc_shl (i:=76) (a:=74) (b:=75) t0 (e 8 (by decide)) rfl (by decide) (by decide)
  let v2 := (m 82) <<< (m 73)
  have hv2 : v2.toNat = 2^Stage49.Randomness.digits n := by simpa only [Nat.one_mul] using route_shift_exact h82 hD room2
  have t2 := alloc_shl (i:=78) (a:=82) (b:=73) t1 (e 9 (by decide)) rfl (by decide) (by decide)
  let u := wr (wr (m) 76 v1) 78 v2
  refine ⟨u,t2,?_,?_,?_⟩
  · simpa [u,wr] using hv1
  · simpa [u,wr] using hv2
  · intro i h76 h78; simp [u,wr,h76,h78]

/-- Independently elaborated 4-step block; only the stated scratch cells may change. -/
theorem route_reps_chunk {d s aliasPC : Nat}
    (hd : (m 123).toNat = d) (hm : (m 74).toNat = s)
    (h82 : (m 82).toNat = 1) (room : 1*2^d < 2^w)
    (e : ∀ i, i < 15 → P.getD (p+i) .reject = (routeTail p aliasPC).getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+10,r,m⟩ 4 ⟨p+14,r,u⟩ ∧
      (u 77).toNat = repetitions d s ∧
      (∀ i, i ≠ 77 → u i = m i) := by
  have t0 := beginTrace P ρ (p+10) r m
  let v1 := (m 82) <<< (m 123)
  have hv1 : v1.toNat = 2^d := by simpa only [Nat.one_mul] using route_shift_exact h82 hd room
  have t1 := alloc_shl (i:=77) (a:=82) (b:=123) t0 (e 10 (by decide)) rfl (by decide) (by decide)
  let v2 := (v1) - (m 82)
  have hv2 : v2.toNat = 2^d-1 := route_sub_exact hv1 h82 (Nat.pow_pos (by decide))
  have t2 := sub (i:=77) (a:=77) (b:=82) t1 (e 11 (by decide)) rfl (by decide) (by decide)
  let v3 := (v2) / (m 74)
  have hv3 : v3.toNat = (2^d-1)/s := route_div_exact hv2 hm
  have t3 := prep_div (i:=77) (a:=77) (b:=74) t2 (e 12 (by decide)) rfl (by decide) (by decide)
  let v4 := (v3) + (m 82)
  have hv4 : v4.toNat = repetitions d s := by
    unfold repetitions
    have hp : 0 < 2^d := Nat.pow_pos (by decide)
    have hl := Nat.div_le_self (2^d-1) s
    rw [Nat.one_mul] at room
    exact alloc_add_exact hv3 h82 (by omega)
  have t4 := add (i:=77) (a:=77) (b:=82) t3 (e 13 (by decide)) rfl (by decide) (by decide)
  let u := wr (wr (wr (wr (m) 77 v1) 77 v2) 77 v3) 77 v4
  refine ⟨u,t4,?_,?_⟩
  · simpa [u,wr] using hv4
  · intro i h77; simp [u,wr,h77]

theorem route_branch_chunk {n d s aliasPC : Nat}
    (hl : (m 76).toNat = s*2^((n+1)/2-d))
    (hr : (m 78).toNat = 2^Stage49.Randomness.digits n)
    (e : ∀ i, i < 15 → P.getD (p+i) .reject = (routeTail p aliasPC).getD i .reject)
    (ρ : Mem w) (r : Nat) :
    Traced P ρ ⟨p+14,r,m⟩ 1
      ⟨if directCriterion n d s then p+15 else aliasPC,r,m⟩ := by
  have t := branch (a:=78) (b:=76) (i:=aliasPC)
    (beginTrace P ρ (p+14) r m) (e 14 (by decide)) (by decide) (by decide)
  have cond : m 78 < m 76 ↔ ¬directCriterion n d s := by
    rw [BitVec.lt_def,hr,hl]
    unfold directCriterion
    omega
  by_cases h : directCriterion n d s
  · rw [ite_eq_left h]
    rw [ite_eq_right (by intro hh; exact (cond.mp hh) h)] at t
    exact t
  · rw [ite_eq_right h]
    rw [ite_eq_left (cond.mpr h)] at t
    exact t

theorem route_tail_trace {n d s aliasPC : Nat}
    (hn : (m 126).toNat = n) (hd : (m 123).toNat = d)
    (hm : (m 74).toNat = s) (hs : 0 < s) (hsc : s ≤ 2^d)
    (h70 : (m 70).toNat = 487148) (h71 : (m 71).toNat = 1000000)
    (h82 : (m 82).toNat = 1)
    (hD : Stage49.Randomness.digits n ≤ (n+1)/2) (hdh : d ≤ (n+1)/2)
    (cap : 1000000*(n+1) < 2^w) (exp : 2^((n+1)/2) < 2^w)
    (e : ∀ i, i < 15 → P.getD (p+i) .reject = (routeTail p aliasPC).getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 15
      ⟨if directCriterion n d s then p+15 else aliasPC,r,u⟩ ∧
      (u 74).toNat = s ∧ (u 77).toNat = repetitions d s ∧
      (∀ i, i < 69 ∨ 78 < i → u i = m i) := by
  have hexp : 2^((n+1)/2) < 2^w := exp
  have he : s*2^((n+1)/2-d) ≤ 2^((n+1)/2) := by
    have hh := Nat.mul_le_mul_right (2^((n+1)/2-d)) hsc
    rwa [←Nat.pow_add,show d+((n+1)/2-d)=(n+1)/2 by omega] at hh
  have ed : 2^d ≤ 2^((n+1)/2) := Nat.pow_le_pow_right (by decide) hdh
  have eD : 2^Stage49.Randomness.digits n ≤ 2^((n+1)/2) := Nat.pow_le_pow_right (by decide) hD
  have hshift := Nat.lt_of_le_of_lt he hexp
  have hDroom : 1*2^Stage49.Randomness.digits n < 2^w := by
    rw [Nat.one_mul]; exact Nat.lt_of_le_of_lt eD hexp
  have hdroom : 1*2^d < 2^w := by
    rw [Nat.one_mul]; exact Nat.lt_of_le_of_lt ed hexp
  obtain ⟨a,ta,a69,a73,fa⟩ := route_digits_chunk hn h70 h71 h82 cap e ρ r
  have an : (a 126).toNat = n := by rw [fa 126 (by decide) (by decide) (by decide)]; exact hn
  have ad : (a 123).toNat = d := by rw [fa 123 (by decide) (by decide) (by decide)]; exact hd
  have ao : (a 82).toNat = 1 := by rw [fa 82 (by decide) (by decide) (by decide)]; exact h82
  obtain ⟨b,tb,b75,fb⟩ := route_half_chunk an ad a69 ao hdh (by omega) e ρ r
  have bm : (b 74).toNat = s := by
    rw [fb 74 (by decide),fa 74 (by decide) (by decide) (by decide)]; exact hm
  have bD : (b 73).toNat = Stage49.Randomness.digits n := by rw [fb 73 (by decide)]; exact a73
  have bo : (b 82).toNat = 1 := by rw [fb 82 (by decide)]; exact ao
  obtain ⟨c,tc,c76,c78,fc⟩ := route_compare_chunk bm b75 bD bo hshift hDroom e ρ r
  have cd : (c 123).toNat = d := by rw [fc 123 (by decide) (by decide),fb 123 (by decide)]; exact ad
  have cm : (c 74).toNat = s := by rw [fc 74 (by decide) (by decide)]; exact bm
  have co : (c 82).toNat = 1 := by rw [fc 82 (by decide) (by decide)]; exact bo
  obtain ⟨u,tu,ur,fu⟩ := route_reps_chunk cd cm co hdroom e ρ r
  have ul : (u 76).toNat = s*2^((n+1)/2-d) := by rw [fu 76 (by decide)]; exact c76
  have uh : (u 78).toNat = 2^Stage49.Randomness.digits n := by rw [fu 78 (by decide)]; exact c78
  have tf := route_branch_chunk ul uh e ρ r
  refine ⟨u,?_,?_,ur,?_⟩
  · exact ((((ta.join tb).join tc).join tu).join tf)
  · rw [fu 74 (by decide)]; exact cm
  · intro i hi
    rw [fu i (by omega),fc i (by omega) (by omega),fb i (by omega),fa i (by omega) (by omega) (by omega)]

/-- One fixed relocatable branch fragment, with exact maximum, integer
    ceiling repetition count and an unchanged random cursor. -/
theorem route_prefix_trace {n d s1 s2 aliasPC : Nat}
    (hn : (m 126).toNat = n) (hd : (m 123).toNat = d)
    (h1 : (m 99).toNat = s1) (h2 : (m 102).toNat = s2)
    (cap : 1000000*(n+1) < 2^w)
    (pre tail : List Instr) (ρ : Mem w) (r : Nat) :
    let p := pre.length
    let P := pre ++ (routeCode p aliasPC ++ tail)
    ∃ k ≤ 65, ∃ c, Traced P ρ ⟨p,r,m⟩ k ⟨p+65,r,c⟩ ∧
      (c 126).toNat = n ∧ (c 123).toNat = d ∧
      (c 74).toNat = max s1 s2 ∧ (c 70).toNat = 487148 ∧
      (c 71).toNat = 1000000 ∧ (c 82).toNat = 1 ∧
      (∀ i, (i < 69 ∨ 78 < i) → i ≠ 82 → i ≠ 83 → c i = m i) := by
  dsimp only
  let p := pre.length
  let P := pre ++ (routeCode p aliasPC ++ tail)
  obtain ⟨hw,hnumer,hdenom⟩ := route_constant_bounds cap
  have loc (a b c : List Instr) (k i : Nat) (ha : a.length = k) (hi : i < b.length) :
      (a ++ (b ++ c)).getD (k+i) .reject = b.getD i .reject := by
    subst k
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left hi]
  have e0 : ∀ i, i < 6 → P.getD (p+i) .reject = (routeMax p).getD i .reject := by
    intro i hi
    have eq : P = pre ++ (routeMax p ++ (routeNumerator ++ routeDenominator ++ routeTail (p+65) aliasPC ++ tail)) := by
      simp only [P,routeCode,List.append_assoc]
    rw [eq]
    exact loc _ _ _ _ i rfl hi
  have e1 : ∀ i, i < 32 → P.getD (p+6+i) .reject = routeNumerator.getD i .reject := by
    intro i hi
    have eq : P = (pre++routeMax p) ++ (routeNumerator ++ (routeDenominator ++ routeTail (p+65) aliasPC ++ tail)) := by
      simp only [P,routeCode,List.append_assoc]
    rw [eq]
    exact loc _ _ _ _ i (by simp only [List.length_append,p]; rfl) hi
  have e2 : ∀ i, i < 27 → P.getD (p+38+i) .reject = routeDenominator.getD i .reject := by
    intro i hi
    have eq : P = (pre++routeMax p++routeNumerator) ++ (routeDenominator ++ (routeTail (p+65) aliasPC ++ tail)) := by
      simp only [P,routeCode,List.append_assoc]
    rw [eq]
    exact loc _ _ _ _ i (by simp only [List.length_append,p]; rfl) hi
  obtain ⟨k,hk,a,ta,ha,oneA,fa⟩ := route_max_trace hw e0 ρ r
  obtain ⟨b,tb,hb,oneB,fb⟩ := routeNumerator_trace (m:=a) hw hnumer e1 ρ r
  have tc' : ∀ i, i < 27 → P.getD (p+6+32+i) .reject = routeDenominator.getD i .reject := by
    simpa only [show p+6+32=p+38 by omega] using e2
  obtain ⟨c,tc,hc,oneC,fc⟩ := routeDenominator_trace (m:=b) hw hdenom tc' ρ r
  have carry (i : Nat) (h74 : i ≠ 74) (h70 : i ≠ 70) (h71 : i ≠ 71) (h82 : i ≠ 82) (h83 : i ≠ 83) :
      c i = m i := by rw [fc i h71 h82,fb i h70 h82,fa i h74 h82 h83]
  have cn : (c 126).toNat = n := by rw [carry 126 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hn
  have cd : (c 123).toNat = d := by rw [carry 123 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hd
  have cm : (c 74).toNat = max s1 s2 := by
    rw [fc 74 (by decide) (by decide),fb 74 (by decide) (by decide),ha,h1,h2]
  have c70 : (c 70).toNat = 487148 := by rw [fc 70 (by decide) (by decide)]; exact hb
  refine ⟨k+32+27,by omega,c,?_,cn,cd,cm,c70,hc,oneC,?_⟩
  · simpa only [show p+6+32+27=p+65 by omega] using (ta.join tb).join tc
  · intro i hi h82 h83; exact carry i (by omega) (by omega) (by omega) h82 h83

theorem route_tail_placed (pre tail : List Instr) (aliasPC : Nat) :
    let p := pre.length
    let P := pre ++ (routeCode p aliasPC ++ tail)
    ∀ i, i < 15 → P.getD (p+65+i) .reject = (routeTail (p+65) aliasPC).getD i .reject := by
  dsimp only
  let p := pre.length
  let pref := pre++routeMax p++routeNumerator++routeDenominator
  have hlen : pref.length = p+65 := by
    simp only [pref,List.length_append,p]
    rfl
  intro i hi
  have eq : pre ++ (routeCode p aliasPC ++ tail) = pref ++ (routeTail (p+65) aliasPC ++ tail) := by
    simp only [pref,routeCode,List.append_assoc]
  rw [eq,←hlen]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (show i < (routeTail pref.length aliasPC).length from hi)]

theorem route_trace {n d s1 s2 aliasPC : Nat}
    (hn : (m 126).toNat = n) (hd : (m 123).toNat = d)
    (h1 : (m 99).toNat = s1) (h2 : (m 102).toNat = s2)
    (hpos : 0 < max s1 s2) (hs : max s1 s2 ≤ 2^d)
    (hdh : d ≤ (n+1)/2) (hD : Stage49.Randomness.digits n ≤ (n+1)/2)
    (cap : 1000000*(n+1) < 2^w) (exp : 2^((n+1)/2) < 2^w)
    (pre tail : List Instr) (ρ : Mem w) (r : Nat) :
    let p := pre.length
    let P := pre ++ (routeCode p aliasPC ++ tail)
    ∃ k ≤ 80, ∃ u, Traced P ρ ⟨p,r,m⟩ k
      ⟨if directCriterion n d (max s1 s2) then p+80 else aliasPC,r,u⟩ ∧
      (u 74).toNat = max s1 s2 ∧
      (u 77).toNat = repetitions d (max s1 s2) ∧
      (∀ i, (i < 69 ∨ 78 < i) → i ≠ 82 → i ≠ 83 → u i = m i) := by
  dsimp only
  obtain ⟨k,hk,c,tc,cn,cd,cm,c70,c71,c82,fc⟩ :=
    route_prefix_trace hn hd h1 h2 cap pre tail ρ r
  obtain ⟨u,tu,um,ur,fu⟩ :=
    route_tail_trace cn cd cm hpos hs c70 c71 c82 hD hdh cap exp
      (route_tail_placed pre tail aliasPC) ρ r
  refine ⟨k+15,by omega,u,?_,um,ur,?_⟩
  · simpa only [show pre.length+65+15=pre.length+80 by omega] using tc.join tu
  · intro i hi h82 h83
    exact (fu i hi).trans (fc i hi h82 h83)

#print axioms repetitions_spec
#print axioms route_dims
#print axioms alias_repetitions
#print axioms support_count_bound
#print axioms route_max_trace
#print axioms routeNumerator_trace
#print axioms routeDenominator_trace
#print axioms route_digit_bounds
#print axioms route_constant_bounds
#print axioms route_digits_chunk
#print axioms route_half_chunk
#print axioms route_compare_chunk
#print axioms route_reps_chunk
#print axioms route_branch_chunk
#print axioms route_tail_trace
#print axioms route_prefix_trace
#print axioms route_tail_placed
#print axioms route_trace
end Stage51.Composition
