import Routed51

/-! Export additional actual route outputs without changing any existing
    declaration, instruction list or previously verified route proof.
    The same composition uses the existing physical chunk lemmas; the
    initial maximum proof additionally exposes its already computed zero.
    These stronger companion statements serve the direct builder and
    alias continuation, not a separate route. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Lifted (bias)
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
section Route
variable {w p : Nat} {P : List Instr} {m : Mem w}

theorem route_max_outputs (hw : 0 < w)
    (e : ∀ i, i < 6 → P.getD (p+i) .reject = (routeMax p).getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ k ≤ 5, ∃ u, Traced P ρ ⟨p,r,m⟩ k ⟨p+6,r,u⟩ ∧
      (u 74).toNat = max (m 99).toNat (m 102).toNat ∧
      (u 82).toNat = 1 ∧ u 83 = 0 ∧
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
    refine ⟨4,by decide,u,?_,?_,?_,?_,?_⟩
    · simpa only [show p+5+1=p+6 by omega] using t4
    · simp [u,wr,a,b,h0,Nat.max_eq_right (Nat.le_of_lt hl)]
    · simp [u,v,wr,hw,oneNat]
    · simp [u,v,wr]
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
    refine ⟨5,by decide,u,t5,?_,?_,?_,?_⟩
    · simp [u,wr,a,b,h0,Nat.max_eq_left (by omega : (m 102).toNat ≤ (m 99).toNat)]
    · simp [u,v,wr,hw,oneNat]
    · simp [u,v,wr]
    · intro i h74 h82 h83; simp [u,v,wr,h74,h82,h83]

theorem route_prefix_outputs {n d s1 s2 aliasPC : Nat}
    (hn : (m 126).toNat = n) (hd : (m 123).toNat = d)
    (h1 : (m 99).toNat = s1) (h2 : (m 102).toNat = s2)
    (cap : 1000000*(n+1) < 2^w)
    (pre tail : List Instr) (ρ : Mem w) (r : Nat) :
    let p := pre.length
    let P := pre ++ (routeCode p aliasPC ++ tail)
    ∃ k ≤ 65, ∃ c, Traced P ρ ⟨p,r,m⟩ k ⟨p+65,r,c⟩ ∧
      (c 126).toNat = n ∧ (c 123).toNat = d ∧
      (c 74).toNat = max s1 s2 ∧ (c 70).toNat = 487148 ∧
      (c 71).toNat = 1000000 ∧ (c 82).toNat = 1 ∧ c 83 = 0 ∧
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
  obtain ⟨k,hk,a,ta,ha,oneA,zeroA,fa⟩ := route_max_outputs hw e0 ρ r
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
  refine ⟨k+32+27,by omega,c,?_,cn,cd,cm,c70,hc,oneC,?_,?_⟩
  · simpa only [show p+6+32+27=p+65 by omega] using (ta.join tb).join tc
  · rw [fc 83 (by decide) (by decide),fb 83 (by decide) (by decide)]; exact zeroA
  · intro i hi h82 h83; exact carry i (by omega) (by omega) (by omega) h82 h83

theorem route_tail_outputs {n d s aliasPC : Nat}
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
      (u 78).toNat = 2^Stage49.Randomness.digits n ∧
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
  refine ⟨u,?_,?_,ur,uh,?_⟩
  · exact ((((ta.join tb).join tc).join tu).join tf)
  · rw [fu 74 (by decide)]; exact cm
  · intro i hi
    rw [fu i (by omega),fc i (by omega) (by omega),fb i (by omega),fa i (by omega) (by omega) (by omega)]

theorem route_outputs {n d s1 s2 aliasPC : Nat}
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
      (u 78).toNat = 2^Stage49.Randomness.digits n ∧ (u 82).toNat = 1 ∧ u 83 = 0 ∧
      (∀ i, (i < 69 ∨ 78 < i) → i ≠ 82 → i ≠ 83 → u i = m i) := by
  dsimp only
  obtain ⟨k,hk,c,tc,cn,cd,cm,c70,c71,c82,c83,fc⟩ :=
    route_prefix_outputs hn hd h1 h2 cap pre tail ρ r
  obtain ⟨u,tu,um,ur,uc,fu⟩ :=
    route_tail_outputs cn cd cm hpos hs c70 c71 c82 hD hdh cap exp
      (route_tail_placed pre tail aliasPC) ρ r
  refine ⟨k+15,by omega,u,?_,um,ur,uc,?_,?_,?_⟩
  · simpa only [show pre.length+65+15=pre.length+80 by omega] using tc.join tu
  · rw [fu 82 (Or.inr (by decide))]; exact c82
  · rw [fu 83 (Or.inr (by decide))]; exact c83
  · intro i hi h82 h83
    exact (fu i hi).trans (fc i hi h82 h83)
end Route

theorem opening_route_outputs {n : Nat} {x : Instance n}
    (direct alias : List Instr) (ρ m : Memory x)
    (hg : Stage49.Bounds.guarded n x.bits)
    (hs : Seal x m (Stage49.Bounds.ticks n)) (hc : Copied x m) :
    let d := Stage49.RAM.middle n
    let I := Stage49.Ties.dest n
    let P := Stage50.Path.source (routedMiddle direct alias)
    ∃ (N : Nat) (z u v out : Memory x) (l1 l2 : List Nat) (t : Nat),
      let T := Stage49.Ties.scale n N
      let A := gatherBase I n T
      let xs := pairFlags z I (Stage49.Randomness.splitMask ρ (2*d) d n)
      let H := 1+rawTotal (fun k => (u (A+k)).toNat) (2*d)
      let U := «universe» H
      let a := segmentPlan (A+4*d) (A+2*d) d U (BitVec.ofNat (wordLength n x.bits) (bias H))
      let b := segmentPlan (A+4*d+2*2^d+2+U) (A+3*d) d U
        (BitVec.ofNat (wordLength n x.bits) (bias H))
      let s := max l1.length l2.length
      t ≤ 57*n+34+19+24*d+48*2^d+34*d+78+80 ∧
      Stage49.RAM.Ready x ρ m 0 N z ∧
      Traced P ρ ⟨0,0,m⟩ t
        ⟨if directCriterion n d s then 328 else 328+direct.length,n+2*d,out⟩ ∧
      Seal x out (Stage49.Bounds.ticks n) ∧
      Stage51.Lookup.Bank out a.D a.S a.U l1 ∧ Stage51.Lookup.Bank out b.D b.S b.U l2 ∧
      (∀ i, (i < 69 ∨ 78 < i) → i ≠ 82 → i ≠ 83 → out i = v i) ∧
      Stage51.Enum.Arr out A (selectCore true xs) ∧
      Stage51.Enum.Arr out (A+d) (selectCore false xs) ∧
      (selectCore true xs).length = d ∧ (selectCore false xs).length = d ∧
      l1.Nodup ∧ l2.Nodup ∧
      (∀ k, k ∈ l1 ↔ ∃ i, i < 2^d ∧ bias H+maskSum (fun j => (out (A+j)).toNat) d i = k) ∧
      (∀ k, k ∈ l2 ↔ ∃ i, i < 2^d ∧ bias H+maskSum (fun j => (out (A+d+j)).toNat) d i = k) ∧
      (out 99).toNat = l1.length ∧ (out 102).toNat = l2.length ∧
      (out 74).toNat = s ∧ (out 77).toNat = repetitions d s ∧
      (out 78).toNat = 2^Stage49.Randomness.digits n ∧ (out 82).toNat = 1 ∧ out 83 = 0 ∧
      (out 97).toNat = a.D ∧ (out 98).toNat = a.S ∧ (out 100).toNat = b.D ∧ (out 101).toNat = b.S ∧
      (out 126).toNat = n ∧ (out 127).toNat = I ∧
      (out 123).toNat = d ∧ (out 84).toNat = d ∧ (out 63).toNat = 2*H ∧
      (out 7).toNat = T ∧ out 7 = z 7 ∧ out 15 = z 15 ∧
      (∀ i, i < n+2*d → out (I+i) = z (I+i)) ∧
      0 < s ∧ s ≤ 2^d ∧
      (¬directCriterion n d s → repetitions d s ≤ 2^((n+1)/2-Stage49.Randomness.digits n)) := by
  dsimp only
  let d := Stage49.RAM.middle n
  let I := Stage49.Ties.dest n
  let tail := routeCode 248 (328+direct.length) ++ (direct ++ alias)
  let mid := routedMiddle direct alias
  let P := Stage50.Path.source mid
  let pre := Stage50.Opening.first ++ ordinaryLead
  let allpre := Stage50.Opening.first ++ mid
  let rest := direct ++ (alias ++ (Stage50.Endgame.setup ++
      (Stage50.Emit.code (allpre.length+10) ++
        Stage50.Find.code ((allpre ++ Stage50.Endgame.setup) ++
          Stage50.Emit.code (allpre.length+10)).length)))
  have plen : pre.length = 248 := rfl
  have form : P = pre ++ (routeCode pre.length (328+direct.length) ++ rest) := by
    rw [plen]
    simp only [P,Stage50.Path.source,Stage50.Endgame.full,Stage50.Find.body,
      rest,allpre,mid,pre,routedMiddle,List.append_assoc]
  obtain ⟨j,hj,N,z,u,v,l1,l2,k,hk,hready,tj,tg,tk,whole,sv,ar1,ar2,hl,hr,
    bk1,bk2,nd1,nd2,mem1,mem2,g97,g98,g99,g100,g101,g102,dd1,dd2,rad,fac,f7,f15,streams⟩ :=
    opening_gather_ordinary tail ρ m hg hs hc
  let T := Stage49.Ties.scale n N
  let A := gatherBase I n T
  let H := 1+rawTotal (fun k => (u (A+k)).toNat) (2*d)
  have hI : 128 ≤ I := by unfold I Stage49.Ties.dest; have := hs.hn; omega
  have hA : 128 ≤ A := by unfold A gatherBase; omega
  have hn : 1024 ≤ n := Nat.le_trans (by decide : 1024 ≤ 2^256) hg.1
  obtain ⟨hdh,hD⟩ := route_dims hn
  obtain ⟨cap,exp⟩ := route_scalar_room (b:=x.bits) hn
  obtain ⟨hp1,hs1⟩ := support_count_bound (fun j => (v (A+j)).toNat) d (bias H) l1 nd1 mem1
  obtain ⟨hp2,hs2⟩ := support_count_bound (fun j => (v (A+d+j)).toNat) d (bias H) l2 nd2 mem2
  have hp : 0 < max l1.length l2.length := by omega
  have hmax : max l1.length l2.length ≤ 2^d := Nat.max_le.mpr ⟨hs1,hs2⟩
  obtain ⟨r,hrout,out,tr,om,orr,oc,oo,oz,fr⟩ := route_outputs sv.len dd1 g99 g102 hp hmax hdh hD cap exp
    pre rest ρ (n+2*d)
  rw [←form,plen] at tr
  have final := whole.join tr
  have high (i : Nat) (hi : 127 ≤ i) : out i = v i :=
    fr i (Or.inr (by omega)) (by omega) (by omega)
  have low (i : Nat) (hi : i < 69) : out i = v i :=
    fr i (Or.inl hi) (by omega) (by omega)
  have eq1 : (fun j => (out (A+j)).toNat) = (fun j => (v (A+j)).toNat) := by
    funext j; rw [high _ (by omega)]
  have eq2 : (fun j => (out (A+d+j)).toNat) = (fun j => (v (A+d+j)).toNat) := by
    funext j; rw [high _ (by omega)]
  refine ⟨N,z,u,v,out,l1,l2,j+(19+24*d)+k+r,?_,hready,final,traced_keeps_seal tr sv,
    bank_preserve_high bk1 high,bank_preserve_high bk2 high,fr,?_,?_,hl,hr,nd1,nd2,?_,?_,?_,?_,om,orr,oc,oo,oz,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hp,hmax,?_⟩
  · omega
  · intro i a hi
    change out (A+i) = a
    rw [high (A+i) (by omega)]
    exact ar1 i a hi
  · intro i a hi
    change out (A+d+i) = a
    rw [high (A+d+i) (by omega)]
    exact ar2 i a hi
  · intro a; rw [eq1]; exact mem1 a
  · intro a; rw [eq2]; exact mem2 a
  · rw [fr 99 (Or.inr (by decide)) (by decide) (by decide)]; exact g99
  · rw [fr 102 (Or.inr (by decide)) (by decide) (by decide)]; exact g102
  · rw [fr 97 (Or.inr (by decide)) (by decide) (by decide)]; exact g97
  · rw [fr 98 (Or.inr (by decide)) (by decide) (by decide)]; exact g98
  · rw [fr 100 (Or.inr (by decide)) (by decide) (by decide)]; exact g100
  · rw [fr 101 (Or.inr (by decide)) (by decide) (by decide)]; exact g101
  · rw [fr 126 (Or.inr (by decide)) (by decide) (by decide)]; exact sv.len
  · rw [high 127 (by omega),sv.boundary]; unfold Stage49.Ties.dest; omega
  · rw [fr 123 (Or.inr (by decide)) (by decide) (by decide)]; exact dd1
  · rw [fr 84 (Or.inr (by decide)) (by decide) (by decide)]; exact dd2
  · rw [low 63 (by decide)]; exact rad
  · rw [low 7 (by decide)]; exact fac
  · exact (low 7 (by decide)).trans f7
  · exact (low 15 (by decide)).trans f15
  · intro i hi; exact (high _ (by omega)).trans (streams i hi)
  · exact alias_repetitions hp hdh hD

#print axioms route_max_outputs
#print axioms route_prefix_outputs
#print axioms route_tail_outputs
#print axioms route_outputs
#print axioms opening_route_outputs
end Stage51.Composition
