import Opening51
import Route51

/-! Routing on the actual two distinct ordinary support counts.
    Direct and alias are continuation code lists; no correctness of those
    as-yet unfinished continuations is assumed or asserted. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Lifted (bias)
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

def routedMiddle (direct alias : List Instr) : List Instr :=
  ordinaryLead ++ (routeCode 248 (328+direct.length) ++ (direct ++ alias))

theorem routedMiddle_length (direct alias : List Instr) :
    (routedMiddle direct alias).length = 271+direct.length+alias.length := by
  simp only [routedMiddle,List.length_append,ordinaryLead_length,routeCode_length]
  omega

/-- The branch trace is joined to the actual original sealed entry.
    Every cell outside routing scratch is preserved from the ordinary
    state, including both raw cores, the split flags and bank contents. -/
theorem opening_route_trace {n : Nat} {x : Instance n}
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
  obtain ⟨r,hrout,out,tr,om,orr,fr⟩ := route_trace sv.len dd1 g99 g102 hp hmax hdh hD cap exp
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
    bank_preserve_high bk1 high,bank_preserve_high bk2 high,fr,?_,?_,hl,hr,nd1,nd2,?_,?_,?_,?_,om,orr,?_,?_,?_,?_,?_,?_,?_,hp,hmax,?_⟩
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
  · rw [fr 123 (Or.inr (by decide)) (by decide) (by decide)]; exact dd1
  · rw [fr 84 (Or.inr (by decide)) (by decide) (by decide)]; exact dd2
  · rw [low 63 (by decide)]; exact rad
  · rw [low 7 (by decide)]; exact fac
  · exact (low 7 (by decide)).trans f7
  · exact (low 15 (by decide)).trans f15
  · intro i hi; exact (high _ (by omega)).trans (streams i hi)
  · exact alias_repetitions hp hdh hD

#print axioms routedMiddle_length
#print axioms opening_route_trace
end Stage51.Composition
