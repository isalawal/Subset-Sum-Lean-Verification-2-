import AliasVisit51
import Compact50

/-! Physical visit boundaries for the existing 88-instruction alias
    traversal. Debit is before the first corrected lookup. No extra
    draws, changes to skip intervals, or name-bank clearing per visit. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Fix (Placed)
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}

def AliasVisitAt (P : List Instr) (p : Nat) : Prop :=
  ∀ i, i<88 → P.getD (p+i) .reject=(aliasVisitCode p).getD i .reject

/-- Actual initial interval registers. -/
theorem alias_visit_start (e : AliasVisitAt P p) (r : Nat) (zero : m 83=0) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 3 ⟨p+3,r,u⟩ ∧
      u 20=m 16 ∧ u 21=m 18 ∧ u 22=0 ∧
      (∀ a, a≠20 → a≠21 → a≠22 → u a=m a) := by
  have a := add (i:=20) (a:=16) (b:=83) (beginTrace P ρ p r m) (e 0 (by decide)) rfl (by decide) (by decide)
  have b := add (i:=21) (a:=18) (b:=83) a (e 1 (by decide)) rfl (by decide) (by decide)
  have c := add (i:=22) (a:=83) (b:=83) b (e 2 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,c,?_,?_,?_,?_⟩ <;> try simp [wr,zero]
  intro a h1 h2 h3; simp [wr,h1,h2,h3]

theorem alias_visit_live (e : AliasVisitAt P p) (r : Nat) (h : m 20<m 21) :
    Traced P ρ ⟨p+3,r,m⟩ 1 ⟨p+10,r,m⟩ := by
  have t := branch (a:=20) (b:=21) (i:=p+10) (beginTrace P ρ (p+3) r m) (e 3 (by decide)) (by decide) (by decide)
  rw [ite_eq_left h] at t
  exact t

/-- The empty first interval switches to [j1,hi), never visiting
    the exact-matching interval [j0,j1). -/
theorem alias_visit_switch (e : AliasVisitAt P p) (r : Nat)
    (h : ¬m 20<m 21) (first : m 22<m 82) (zero : m 83=0)
    (un : m 83<m 82) :
    ∃ u, Traced P ρ ⟨p+3,r,m⟩ 6 ⟨p+3,r,u⟩ ∧
      u 20=m 19 ∧ u 21=m 17 ∧ u 22=m 82 ∧
      (∀ a, a≠20 → a≠21 → a≠22 → u a=m a) := by
  have t1 := branch (a:=20) (b:=21) (i:=p+10) (beginTrace P ρ (p+3) r m) (e 3 (by decide)) (by decide) (by decide)
  rw [ite_eq_right h] at t1
  have t2 := branch (a:=22) (b:=82) (i:=p+6) t1 (e 4 (by decide)) (by decide) (by decide)
  rw [ite_eq_left first] at t2
  have t3 := add (i:=20) (a:=19) (b:=83) t2 (e 6 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=21) (a:=17) (b:=83) t3 (e 7 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=22) (a:=82) (b:=83) t4 (e 8 (by decide)) rfl (by decide) (by decide)
  have t6 := branch (a:=83) (b:=82) (i:=p+3) t5 (e 9 (by decide)) (by decide) (by decide)
  change Traced P ρ ⟨p+3,r,m⟩ 6 ⟨if m 83<m 82 then p+3 else p+10,r,
    wr (wr (wr m 20 (m 19+m 83)) 21 (m 17+m 83)) 22 (m 82+m 83)⟩ at t6
  rw [ite_eq_left un] at t6
  refine ⟨_,t6,?_,?_,?_,?_⟩ <;> try simp [wr,zero]
  intro a h1 h2 h3; simp [wr,h1,h2,h3]

theorem alias_visit_done (e : AliasVisitAt P p) (r : Nat)
    (h : ¬m 20<m 21) (second : ¬m 22<m 82) (un : m 83<m 82) :
    Traced P ρ ⟨p+3,r,m⟩ 3 ⟨p+88,r,m⟩ := by
  have t1 := branch (a:=20) (b:=21) (i:=p+10) (beginTrace P ρ (p+3) r m) (e 3 (by decide)) (by decide) (by decide)
  rw [ite_eq_right h] at t1
  have t2 := branch (a:=22) (b:=82) (i:=p+6) t1 (e 4 (by decide)) (by decide) (by decide)
  rw [ite_eq_right second] at t2
  have t3 := branch (a:=83) (b:=82) (i:=p+88) t2 (e 5 (by decide)) (by decide) (by decide)
  rw [ite_eq_left un] at t3
  exact t3

/-- Debit and load a right record. Addresses use exact bitvector
    addition, and the caller proves their no-wrap/disjoint layout. -/
theorem alias_visit_read (e : AliasVisitAt P p) (r : Nat)
    (paid : m 83<m 23)
    (h1 : 128≤(m 51+m 20).toNat)
    (h2 : 128≤(m 100+m (m 51+m 20).toNat).toNat)
    (h3 : 128≤(m 52+m 20).toNat)
    (h4 : 128≤(m 53+m 20).toNat) :
    ∃ u, Traced P ρ ⟨p+10,r,m⟩ 10 ⟨p+21,r,u⟩ ∧
      u 23=m 23-m 82 ∧
      u 91=m (m 100+m (m 51+m 20).toNat).toNat ∧
      u 89=m (m 52+m 20).toNat ∧ u 93=m (m 53+m 20).toNat ∧
      (∀ a, a≠23 → a≠91 → a≠89 → a≠93 → u a=m a) := by
  have t1 := branch (a:=83) (b:=23) (i:=p+12) (beginTrace P ρ (p+10) r m) (e 10 (by decide)) (by decide) (by decide)
  rw [ite_eq_left paid] at t1
  have t2 := sub (i:=23) (a:=23) (b:=82) t1 (e 12 (by decide)) rfl (by decide) (by decide)
  let v := wr m 23 (m 23-m 82)
  have t2' : Traced P ρ ⟨p+10,r,m⟩ 2 ⟨p+13,r,v⟩ := t2
  have t3 := add (i:=91) (a:=51) (b:=20) t2' (e 13 (by decide)) rfl (by decide) (by decide)
  let a := wr v 91 (m 51+m 20)
  have t3' : Traced P ρ ⟨p+10,r,m⟩ 3 ⟨p+14,r,a⟩ := t3
  have t4 := load (i:=91) (a:=91) t3' (e 14 (by decide)) rfl (by decide)
    (show (m 51+m 20).toNat≠8 by omega)
  let z := wr a 91 (m (m 51+m 20).toNat)
  have t4' : Traced P ρ ⟨p+10,r,m⟩ 4 ⟨p+15,r,z⟩ := by
    change Traced P ρ ⟨p+10,r,m⟩ 4 ⟨p+15,r,wr a 91 (a (m 51+m 20).toNat)⟩ at t4
    rw [show a (m 51+m 20).toNat=m (m 51+m 20).toNat by simp only [a,v,wr,if_neg (show (m 51+m 20).toNat≠91 by omega),if_neg (show (m 51+m 20).toNat≠23 by omega)]] at t4
    exact t4
  have t5 := add (i:=91) (a:=100) (b:=91) t4' (e 15 (by decide)) rfl (by decide) (by decide)
  let b := wr z 91 (m 100+m (m 51+m 20).toNat)
  have t5' : Traced P ρ ⟨p+10,r,m⟩ 5 ⟨p+16,r,b⟩ := t5
  have t6 := load (i:=91) (a:=91) t5' (e 16 (by decide)) rfl (by decide)
    (show (m 100+m (m 51+m 20).toNat).toNat≠8 by omega)
  let q := wr b 91 (m (m 100+m (m 51+m 20).toNat).toNat)
  have t6' : Traced P ρ ⟨p+10,r,m⟩ 6 ⟨p+17,r,q⟩ := by
    change Traced P ρ ⟨p+10,r,m⟩ 6 ⟨p+17,r,wr b 91 (b (m 100+m (m 51+m 20).toNat).toNat)⟩ at t6
    rw [show b (m 100+m (m 51+m 20).toNat).toNat=m (m 100+m (m 51+m 20).toNat).toNat by
      simp only [b,z,a,v,wr,if_neg (show (m 100+m (m 51+m 20).toNat).toNat≠91 by omega),if_neg (show (m 100+m (m 51+m 20).toNat).toNat≠23 by omega)]] at t6
    exact t6
  have t7 := add (i:=89) (a:=52) (b:=20) t6' (e 17 (by decide)) rfl (by decide) (by decide)
  let c := wr q 89 (m 52+m 20)
  have t7' : Traced P ρ ⟨p+10,r,m⟩ 7 ⟨p+18,r,c⟩ := t7
  have t8 := load (i:=89) (a:=89) t7' (e 18 (by decide)) rfl (by decide)
    (show (m 52+m 20).toNat≠8 by omega)
  let d := wr c 89 (m (m 52+m 20).toNat)
  have t8' : Traced P ρ ⟨p+10,r,m⟩ 8 ⟨p+19,r,d⟩ := by
    change Traced P ρ ⟨p+10,r,m⟩ 8 ⟨p+19,r,wr c 89 (c (m 52+m 20).toNat)⟩ at t8
    rw [show c (m 52+m 20).toNat=m (m 52+m 20).toNat by
      simp only [c,q,b,z,a,v,wr,if_neg (show (m 52+m 20).toNat≠89 by omega),if_neg (show (m 52+m 20).toNat≠91 by omega),if_neg (show (m 52+m 20).toNat≠23 by omega)]] at t8
    exact t8
  have t9 := add (i:=93) (a:=53) (b:=20) t8' (e 19 (by decide)) rfl (by decide) (by decide)
  let f := wr d 93 (m 53+m 20)
  have t9' : Traced P ρ ⟨p+10,r,m⟩ 9 ⟨p+20,r,f⟩ := t9
  have t10 := load (i:=93) (a:=93) t9' (e 20 (by decide)) rfl (by decide)
    (show (m 53+m 20).toNat≠8 by omega)
  let u := wr f 93 (m (m 53+m 20).toNat)
  have t10' : Traced P ρ ⟨p+10,r,m⟩ 10 ⟨p+21,r,u⟩ := by
    change Traced P ρ ⟨p+10,r,m⟩ 10 ⟨p+21,r,wr f 93 (f (m 53+m 20).toNat)⟩ at t10
    rw [show f (m 53+m 20).toNat=m (m 53+m 20).toNat by
      simp only [f,d,c,q,b,z,a,v,wr,if_neg (show (m 53+m 20).toNat≠93 by omega),if_neg (show (m 53+m 20).toNat≠89 by omega),
        if_neg (show (m 53+m 20).toNat≠91 by omega),if_neg (show (m 53+m 20).toNat≠23 by omega)]] at t10
    exact t10
  refine ⟨u,t10',?_,?_,?_,?_,?_⟩ <;> try simp [u,f,d,c,q,b,z,a,v,wr]
  intro addr h1 h2 h3 h4
  simp [u,f,d,c,q,b,z,a,v,wr,h1,h2,h3,h4]

theorem alias_visit_advance (e : AliasVisitAt P p) (r : Nat) (un : m 83<m 82) :
    ∃ u, Traced P ρ ⟨p+86,r,m⟩ 2 ⟨p+3,r,u⟩ ∧
      u 20=m 20+m 82 ∧ (∀ a, a≠20 → u a=m a) := by
  have t1 := add (i:=20) (a:=20) (b:=82) (beginTrace P ρ (p+86) r m) (e 86 (by decide)) rfl (by decide) (by decide)
  have t2 := branch (a:=83) (b:=82) (i:=p+3) t1 (e 87 (by decide)) (by decide) (by decide)
  change Traced P ρ ⟨p+86,r,m⟩ 2 ⟨if m 83<m 82 then p+3 else p+88,r,wr m 20 (m 20+m 82)⟩ at t2
  rw [ite_eq_left un] at t2
  exact ⟨_,t2,by simp [wr],fun a ha => by simp [wr,ha]⟩

#print axioms alias_visit_start
#print axioms alias_visit_live
#print axioms alias_visit_switch
#print axioms alias_visit_done
#print axioms alias_visit_read
#print axioms alias_visit_advance
end Stage51.Composition
