import RetryMask50
namespace Stage50.Check
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage48.RAM Stage49.Recovery Stage49.Machine Stage49.Lock
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n p i z B : Nat} {x : Instance n} {P : List Instr}

/-- The saved mask, all remaining candidates, and the immutable input survive every pass. -/
theorem scan (h : At P p) (ρ m : Memory x) (r j : Nat)
    (hr : Rep x (128*n) z i m) (hj : i+j=n) (hn : 2 ≤ n) :
    ∃ u, Traced P ρ ⟨p+7,r,m⟩ (9*j) ⟨p+7,r,u⟩ ∧ Rep x (128*n) z n u ∧
      ∀ k, 8 ≤ k → u k = m k := by
  induction j generalizing i m with
  | zero =>
    rw [Nat.add_zero] at hj
    subst i
    exact ⟨_,beginTrace _ _ _ _ _,hr,fun _ _ => rfl⟩
  | succ j ih =>
    have a := advance h ρ m r hr (by omega) hn
    obtain ⟨u,b,c,d⟩ := ih _ (arithmetic m hr (by omega)) (by omega)
    refine ⟨u,?_,c,?_⟩
    · rw [show 9*(j+1) = 9+9*j by omega]
      exact a.join b
    · intro k hk
      rw [d k hk]
      simp only [iter,put,ite_eq_right (by omega : k ≠ 0),ite_eq_right (by omega : k ≠ 1),
        ite_eq_right (by omega : k ≠ 2),ite_eq_right (by omega : k ≠ 5),
        ite_eq_right (by omega : k ≠ 6),ite_eq_right (by omega : k ≠ 7)]

theorem finish (h : At P p) (ρ m : Memory x) (r : Nat)
    (hr : Rep x (128*n) z n m) (hn : 2 ≤ n) (hz : (m 55).toNat = z) :
    ∃ j ≤ 5, ∃ u, Frame m u ∧
      ((Traced P ρ ⟨p+7,r,m⟩ j ⟨p+12,r,u⟩ ∧ (u 2).toNat = z ∧ total x z n = x.t) ∨
       (Traced P ρ ⟨p+7,r,m⟩ j ⟨p+21,r,u⟩ ∧ total x z n ≠ x.t)) := by
  have a := branch (i:=p+13) (a:=3) (b:=0) (beginTrace P ρ (p+7) r m) (h 7 (by decide)) (by decide) (by decide)
  rw [ite_eq_right (show ¬m 3 < m 0 by rw [BitVec.lt_def,hr.zero,hr.rem]; omega)] at a
  have b := load (i:=7) (a:=1) a (h 8 (by decide)) rfl (by decide) (by rw [hr.ptr]; omega)
  let u := wr m 7 (m (m 1).toNat)
  have frame : Frame m u := by
    intro k hk _
    simp only [u,wr,ite_eq_right (by omega : k ≠ 7)]
  have v : (u 7).toNat = x.t := by
    change (m (m 1).toNat).toNat = _
    rw [hr.ptr,hr.goal]
  have s : (u 5).toNat = total x z n := hr.acc
  have c := branch (i:=p+21) (a:=5) (b:=7) b (h 9 (by decide)) (by decide) (by decide)
  change Traced P ρ ⟨p+7,r,m⟩ 3 ⟨if u 5 < u 7 then p+21 else p+10,r,u⟩ at c
  simp only [BitVec.lt_def,v,s] at c
  by_cases ha : total x z n < x.t
  · rw [ite_eq_left ha] at c
    exact ⟨3,by decide,u,frame,Or.inr ⟨c,Nat.ne_of_lt ha⟩⟩
  rw [ite_eq_right ha] at c
  have d := branch (i:=p+21) (a:=7) (b:=5) c (h 10 (by decide)) (by decide) (by decide)
  simp only [BitVec.lt_def,v,s] at d
  by_cases hb : x.t < total x z n
  · rw [ite_eq_left hb] at d
    exact ⟨4,by decide,u,frame,Or.inr ⟨d,Nat.ne_of_gt hb⟩⟩
  rw [ite_eq_right hb] at d
  have e := mul (i:=2) (a:=55) (b:=4) d (h 11 (by decide)) rfl (by decide) (by decide)
  refine ⟨5,by decide,_,?_,Or.inl ⟨e,?_,by omega⟩⟩
  · intro k hk he
    simp only [wr,ite_eq_right (by omega : k ≠ 2),frame _ hk he]
  · change (m 55 * m 4).toNat = z
    rw [BitVec.toNat_mul,hr.one,Nat.mul_one,Nat.mod_eq_of_lt (m 55).isLt,hz]

theorem run (h : At P p) (ρ m : Memory x) (r : Nat) (hs : Seal x m B) :
    ∃ j ≤ 9*n+12, ∃ u, Frame m u ∧
      ((Traced P ρ ⟨p,r,m⟩ j ⟨p+12,r,u⟩ ∧ P.getD (p+12) .reject = .accept ∧
         total x (u 2).toNat n = x.t) ∨
       (Traced P ρ ⟨p,r,m⟩ j ⟨p+21,r,u⟩ ∧ total x (m 2).toNat n ≠ x.t)) := by
  obtain ⟨u,a,hu,hz,fr⟩ := init h ρ m r hs
  obtain ⟨v,b,hv,fs⟩ := scan h ρ u r n hu (by omega) hs.hn
  obtain ⟨j,hj,q,fg,c⟩ := finish h ρ v r hv hs.hn (by rw [fs _ (by decide),hz])
  refine ⟨7+9*n+j,by omega,q,extend fr (extend (fun k hk _ => fs k hk) fg),?_⟩
  rcases c with ⟨t,hq,ht⟩ | ⟨t,ht⟩
  · exact Or.inl ⟨(a.join b).join t,h 12 (by decide),by rw [hq,ht]⟩
  · exact Or.inr ⟨(a.join b).join t,ht⟩

#print axioms scan
#print axioms finish
#print axioms run
end Stage50.Check
