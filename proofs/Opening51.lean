import Frames51
import Join50

/-! Concrete prefix of the same Stage50.Path.source program.
The opening consumes the original tape; gathering and ordinary support
construction consume no additional random words. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Lifted (bias)
set_option maxHeartbeats 14000000
set_option maxRecDepth 16384

theorem ready_gather_framed {n N : Nat} {x : Instance n}
    {z initial ρ : Mem (wordLength n x.bits)} {p : Nat} {P : List Instr}
    (h : Stage49.RAM.Ready x ρ initial 0 N z)
    (hseal : Seal x z (Stage49.Bounds.ticks n))
    (room : gatherBase (Stage49.Ties.dest n) n (Stage49.Ties.scale n N)+4*Stage49.RAM.middle n
       < 2^wordLength n x.bits)
    (hp : 0 < Stage49.RAM.middle n)
    (e : GatherSetupAt P p) (loop : GatherAt P (p+19)) (r : Nat) :
    let d := Stage49.RAM.middle n
    let I := Stage49.Ties.dest n
    let T := Stage49.Ties.scale n N
    let A := gatherBase I n T
    let xs := pairFlags z I (Stage49.Randomness.splitMask ρ (2*d) d n)
    ∃ u, Traced P ρ ⟨p,r,z⟩ (19+24*d) ⟨p+31,r,u⟩ ∧
      Stage51.Enum.Arr u A (selectCore true xs) ∧ Stage51.Enum.Arr u (A+d) (selectCore false xs) ∧
      (selectCore true xs).length = d ∧ (selectCore false xs).length = d ∧
      (u 123).toNat = d ∧ (u 84).toNat = d ∧
      (u 7).toNat = T ∧ (u 127).toNat = I ∧
      (u 62).toNat = A+d ∧ (u 63).toNat = A+2*d ∧
      Seal x u (Stage49.Bounds.ticks n) ∧
      (∀ i, 128 ≤ i → (i < A ∨ A+2*d ≤ i) → u i = z i) ∧
      (∀ i, i < 60 → u i = z i) := by
  dsimp only
  let d := Stage49.RAM.middle n
  let I := Stage49.Ties.dest n
  let T := Stage49.Ties.scale n N
  let A := gatherBase I n T
  let bs := Stage49.Randomness.splitMask ρ (2*d) d n
  let xs := pairFlags z I bs
  have hd : 2*d ≤ n := Stage49.RAM.middle_le
  have hI : 128 ≤ I := by unfold I Stage49.Ties.dest; have := hseal.hn; omega
  have hT : 0 < T := by unfold T Stage49.Ties.scale; omega
  have h127 : (z 127).toNat = I := by rw [hseal.boundary]; unfold I Stage49.Ties.dest; omega
  have h2 : (z 2).toNat = I+n+2*d := h.closed.ptr
  have hlen : xs.length = 2*d := by
    change (pairFlags z I bs).length = 2*d
    rw [pairFlags_length]
    simpa only [Nat.zero_add] using h.length
  have hl : (selectCore true xs).length = d := by
    change (selectCore true (pairFlags z I bs)).length = d
    rw [select_count,pairFlags_mask]
    simpa only [Nat.zero_add] using h.balanced
  have hr : (selectCore false xs).length = d := by
    have ht := select_total xs
    omega
  have hnt : n ≤ n*T := by
    have := Nat.mul_le_mul_left n (show 1 ≤ T by omega)
    simpa using this
  have hA : I+n+2*d ≤ A := by unfold A gatherBase; rw [Nat.mul_assoc]; omega
  have hflags : Stage49.Randomness.holds z (I+n) bs := by
    simpa only [Stage49.RAM.flags, Nat.zero_add] using h.mask
  have hroom : A+4*d < 2^wordLength n x.bits := room
  obtain ⟨v,t,src,flags,finish,first,second,dim1,dim2,one,fac,fence,lofr,fr⟩ :=
    gather_setup_trace hI hd hT h127 hseal.len h.factor h2 room e ρ r
  have inv : GatherInv v I (I+n) A (A+d) xs := by
    refine ⟨hI,?_,?_,?_,?_,?_,src,flags,first,second,?_,one,?_,?_⟩
    · rw [hlen]; omega
    · rw [hlen]; exact hA
    · rw [hl]; exact Nat.le_refl _
    · rw [fence]; omega
    · rw [hr]; omega
    · rw [hlen]; exact finish
    · intro i a ha
      rw [fr _ (by omega)]
      exact (pairFlags_read z I (I+n) bs hflags i a ha).1
    · intro i a ha
      rw [fr _ (by omega)]
      exact (pairFlags_read z I (I+n) bs hflags i a ha).2
  obtain ⟨u,tu,iu,ar1,ar2,fu⟩ := gather_all inv loop ρ r
  have hn : xs.isEmpty = false := by
    cases he : xs with
    | nil => rw [he] at hlen; simp at hlen; omega
    | cons a as => rfl
  have tu' : Traced P ρ ⟨p+19,r,v⟩ (24*d) ⟨p+31,r,u⟩ := by
    simpa [hn,hlen,show 12*(2*d)=24*d by omega,show p+19+12=p+31 by omega] using tu
  have keep (i : Nat) (hlo : i < 60 ∨ 63 < i) (hhi : i < 65 ∨ 67 < i) (lo : i < A) :
      u i = v i := fu i hlo hhi (Or.inl lo) (Or.inl (by omega))
  refine ⟨u,t.join tu',ar1,ar2,hl,hr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [keep 123 (by decide) (by decide) (by omega)]; exact dim1
  · rw [keep 84 (by decide) (by decide) (by omega)]; exact dim2
  · rw [keep 7 (by decide) (by decide) (by omega)]; exact fac
  · rw [keep 127 (by decide) (by decide) (by omega)]; exact fence
  · change (u 62).toNat = A+d
    rw [iu.first,hl]
  · change (u 63).toNat = A+2*d
    rw [iu.second,hr]
    omega
  · have low (i : Nat) (h : i < 60 ∨ i = 126) : u i = z i := by
      exact (keep i (by omega) (by omega) (by omega)).trans (lofr i h)
    refine ⟨hseal.hn,?_,?_,?_,hseal.image.low,hseal.image.high,?_,?_⟩
    · simpa only [Stage48.Watchdog.Live,low 8 (by decide),low 9 (by decide),low 10 (by decide)] using hseal.live
    · rw [low 126 (by decide)]; exact hseal.len
    · rw [keep 127 (by decide) (by decide) (by omega)]; rw [fence]; exact h127.symm.trans hseal.boundary
    · intro i hi
      have hw : 128 ≤ 128*n+i := by have := hseal.hn; omega
      have ha : 128*n+i < A := by unfold A gatherBase I Stage49.Ties.dest; omega
      rw [keep _ (by omega) (by omega) ha,fr _ hw]
      exact hseal.image.items i hi
    · have hw : 128 ≤ 128*n+n := by have := hseal.hn; omega
      have ha : 128*n+n < A := by unfold A gatherBase I Stage49.Ties.dest; omega
      rw [keep _ (by omega) (by omega) ha,fr _ hw]
      exact hseal.image.goal
  · intro i hi ho
    change i < A ∨ A+2*d ≤ i at ho
    have hfa : i < A ∨ A+(selectCore true xs).length ≤ i := by
      rw [hl]
      omega
    have hfb : i < A+d ∨ A+d+(selectCore false xs).length ≤ i := by
      rw [hr]
      omega
    exact (fu i (by omega) (by omega) hfa hfb).trans (fr i hi)
  · intro i hi
    exact (keep i (by omega) (by omega) (by omega)).trans (lofr i (Or.inl hi))


def ordinaryLead : List Instr :=
  gatherSetup ++ (gatherCode 76 ++ ordinaryMiddle 88)

theorem ordinaryLead_length : ordinaryLead.length = 191 := rfl

theorem fixed_loc (a b c : List Instr) (k i : Nat) (ha : a.length = k)
    (hi : i < b.length) :
    (a ++ (b ++ c)).getD (k+i) .reject = b.getD i .reject := by
  subst k
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

/-- The actual same-program opening and the ordinary two-bank prefix,
    including both original-index streams and the sealed decoder factor.
    The suffix remains a fixed caller-supplied instruction list, not an oracle. -/
theorem opening_gather_ordinary {n : Nat} {x : Instance n}
    (tail : List Instr) (ρ m : Memory x) (hg : Stage49.Bounds.guarded n x.bits)
    (hs : Seal x m (Stage49.Bounds.ticks n)) (hc : Copied x m) :
    let d := Stage49.RAM.middle n
    let I := Stage49.Ties.dest n
    let P := Stage50.Path.source (ordinaryLead ++ tail)
    ∃ j ≤ 57*n+34, ∃ N z u v l1 l2 t,
      t ≤ 48*2^d+34*d+78 ∧
      Stage49.RAM.Ready x ρ m 0 N z ∧
      let T := Stage49.Ties.scale n N
      let A := gatherBase I n T
      let xs := pairFlags z I (Stage49.Randomness.splitMask ρ (2*d) d n)
      let H := 1+rawTotal (fun k => (u (A+k)).toNat) (2*d)
      let U := «universe» H
      let a := segmentPlan (A+4*d) (A+2*d) d U (BitVec.ofNat (wordLength n x.bits) (bias H))
      let b := segmentPlan (A+4*d+2*2^d+2+U) (A+3*d) d U
        (BitVec.ofNat (wordLength n x.bits) (bias H))
      Traced P ρ ⟨0,0,m⟩ j ⟨57,n+2*d,z⟩ ∧
      Traced P ρ ⟨57,n+2*d,z⟩ (19+24*d) ⟨88,n+2*d,u⟩ ∧
      Traced P ρ ⟨88,n+2*d,u⟩ t ⟨248,n+2*d,v⟩ ∧
      Traced P ρ ⟨0,0,m⟩ (j+(19+24*d)+t) ⟨248,n+2*d,v⟩ ∧
      Seal x v (Stage49.Bounds.ticks n) ∧
      Stage51.Enum.Arr v A (selectCore true xs) ∧
      Stage51.Enum.Arr v (A+d) (selectCore false xs) ∧
      (selectCore true xs).length = d ∧ (selectCore false xs).length = d ∧
      Stage51.Lookup.Bank v a.D a.S a.U l1 ∧ Stage51.Lookup.Bank v b.D b.S b.U l2 ∧
      l1.Nodup ∧ l2.Nodup ∧
      (∀ k, k ∈ l1 ↔ ∃ i, i < 2^d ∧ bias H+maskSum (fun j => (v (A+j)).toNat) d i = k) ∧
      (∀ k, k ∈ l2 ↔ ∃ i, i < 2^d ∧ bias H+maskSum (fun j => (v (A+d+j)).toNat) d i = k) ∧
      (v 97).toNat = a.D ∧ (v 98).toNat = a.S ∧ (v 99).toNat = l1.length ∧
      (v 100).toNat = b.D ∧ (v 101).toNat = b.S ∧ (v 102).toNat = l2.length ∧
      (v 123).toNat = d ∧ (v 84).toNat = d ∧ (v 63).toNat = 2*H ∧
      (v 7).toNat = T ∧ v 7 = z 7 ∧ v 15 = z 15 ∧
      (∀ i, i < n+2*d → v (I+i) = z (I+i)) := by
  dsimp only
  let d := Stage49.RAM.middle n
  let I := Stage49.Ties.dest n
  let mid := ordinaryLead ++ tail
  let P := Stage50.Path.source mid
  let first := Stage50.Opening.first
  let pre := first ++ gatherSetup ++ gatherCode 76
  let allpre := first ++ mid
  let rest := tail ++ (Stage50.Endgame.setup ++
      (Stage50.Emit.code (allpre.length+10) ++
        Stage50.Find.code ((allpre ++ Stage50.Endgame.setup) ++
          Stage50.Emit.code (allpre.length+10)).length))
  have plen : pre.length = 88 := rfl
  have form : P = pre ++ (ordinaryMiddle pre.length ++ rest) := by
    rw [plen]
    simp only [P,Stage50.Path.source,Stage50.Endgame.full,Stage50.Find.body,
      rest,allpre,mid,first,pre,ordinaryLead,List.append_assoc]
  have gform : P = first ++ (gatherSetup ++ (gatherCode 76 ++
      (ordinaryMiddle 88 ++ rest))) := by
    rw [form,plen]
    simp only [pre,List.append_assoc]
  have e : GatherSetupAt P 57 := by
    intro i hi
    rw [gform]
    exact fixed_loc first gatherSetup _ 57 i rfl (by exact hi)
  have loop : GatherAt P (57+19) := by
    intro i hi
    have eq : P = (first ++ gatherSetup) ++ (gatherCode 76 ++ (ordinaryMiddle 88 ++ rest)) := by
      rw [gform]; simp only [List.append_assoc]
    rw [eq]
    exact fixed_loc _ (gatherCode 76) _ 76 i rfl (by exact hi)
  obtain ⟨j,N,z,hj,hready,hseal,tj⟩ := Stage50.Path.enter mid ρ m hg hs hc
  let T := Stage49.Ties.scale n N
  let A := gatherBase I n T
  have hI : 128 ≤ I := by unfold I Stage49.Ties.dest; have := hs.hn; omega
  have hT : 1 ≤ T := by unfold T Stage49.Ties.scale; omega
  have hnt : n ≤ n*T := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hT
  have hd : 2*d ≤ n := Stage49.RAM.middle_le
  have before : I+n+2*d ≤ A := by unfold A gatherBase; rw [Nat.mul_assoc]; omega
  obtain ⟨dpos,room⟩ := ready_gather_conditions hg hready.ceiling
  obtain ⟨u,tg,ar1,ar2,hl,hr,dim1,dim2,fac,fence,ap,bp,su,fg,lg⟩ :=
    ready_gather_framed hready hseal room dpos e loop (n+2*d)
  have oroom := ready_ordinary_room hg hready u ar1 ar2 hl hr
  have hA : 128 ≤ A := by omega
  change (u 127).toNat = I at fence
  have hF : (u 127).toNat ≤ A := by omega
  obtain ⟨t,ht,v,l1,l2,to,sv,bk1,bk2,nd1,nd2,mem1,mem2,g97,g98,g99,g100,g101,g102,
    dd1,dd2,rad,fo⟩ := ordinary_middle_framed (A := A) (d := d) pre rest su ap bp dim1 dim2
      hA dpos hF oroom (n+2*d)
  rw [←form,plen] at to
  change ∀ i, i < 60 ∨ (128 ≤ i ∧ i < A+2*d) → v i = u i at fo
  change ∀ i, 128 ≤ i → (i < A ∨ A+2*d ≤ i) → u i = z i at fg
  have f1 (k : Nat) (hk : k < d) : v (A+k) = u (A+k) :=
    fo _ (Or.inr ⟨by omega,by omega⟩)
  have f2 (k : Nat) (hk : k < d) : v (A+d+k) = u (A+d+k) :=
    fo _ (Or.inr ⟨by omega,by omega⟩)
  -- maskSum inspects only coordinates below d.
  have maskframe (f g : Nat → Nat) (k : Nat) (h : ∀ i, i < k → f i = g i) (i : Nat) :
      maskSum f k i = maskSum g k i := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      simp only [maskSum,ih (fun j hj => h j (by omega)),h k (by omega)]
  refine ⟨j,hj,N,z,u,v,l1,l2,t,ht,hready,tj,tg,to,(tj.join tg).join to,sv,?_,?_,hl,hr,
    bk1,bk2,nd1,nd2,?_,?_,g97,g98,g99,g100,g101,g102,dd1,dd2,rad,?_,?_,?_,?_⟩
  · intro k a' hk
    have hi := (List.getElem?_eq_some_iff.mp hk).choose
    rw [f1 k (by omega)]
    exact ar1 k a' hk
  · intro k a' hk
    have hi := (List.getElem?_eq_some_iff.mp hk).choose
    rw [f2 k (by omega)]
    exact ar2 k a' hk
  · intro k
    rw [mem1 k]
    apply exists_congr
    intro i
    rw [maskframe (fun j => (v (A+j)).toNat) (fun j => (u (A+j)).toNat) d
      (fun j hj => congrArg BitVec.toNat (f1 j hj)) i]
  · intro k
    rw [mem2 k]
    apply exists_congr
    intro i
    rw [maskframe (fun j => (v (A+d+j)).toNat) (fun j => (u (A+d+j)).toNat) d
      (fun j hj => congrArg BitVec.toNat (f2 j hj)) i]
  · rw [fo 7 (Or.inl (by decide))]
    exact fac
  · exact (fo 7 (Or.inl (by decide))).trans (lg 7 (by decide))
  · exact (fo 15 (Or.inl (by decide))).trans (lg 15 (by decide))
  · intro i hi
    exact (fo _ (Or.inr ⟨by omega,by omega⟩)).trans
      (fg _ (by omega) (Or.inl (by omega)))

#print axioms ready_gather_framed
#print axioms ordinaryLead_length
#print axioms opening_gather_ordinary
end Stage51.Composition
