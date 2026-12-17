import Lean
import Submission.Statement

namespace Stage48
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev Increasing (l : List Nat) := l.Pairwise (· < ·)

/-- Merge distinct sorted keys, consuming both equal heads in one step. -/
def combine : Nat → List Nat → List Nat → List Nat
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, _ :: _, _ :: _ => []
  | i+1, a::xs, b::ys =>
    if a < b then a :: combine i xs (b::ys)
    else if b < a then b :: combine i (a::xs) ys
    else a :: combine i xs ys

theorem combine_spec {k : Nat} {xs ys : List Nat}
    (h : xs.length+ys.length ≤ k) (hx : Increasing xs) (hy : Increasing ys) :
    Increasing (combine k xs ys) ∧
    ∀ v, v ∈ combine k xs ys ↔ v ∈ xs ∨ v ∈ ys := by
  induction k generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp_all [combine,Increasing]
  | succ k ih =>
    cases xs with
    | nil => simpa only [combine,List.not_mem_nil,false_or,iff_self,implies_true,and_true] using hy
    | cons a xs =>
      cases ys with
      | nil => simpa only [combine,List.not_mem_nil,or_false,iff_self,implies_true,and_true] using hx
      | cons b ys =>
        simp only [List.length_cons] at h
        obtain ⟨px,tx⟩ := List.pairwise_cons.mp hx
        obtain ⟨py,ty⟩ := List.pairwise_cons.mp hy
        rw [combine]
        split
        · rename_i hab
          obtain ⟨u,v⟩ := ih (xs:=xs) (ys:=b::ys) (by simp; omega) tx hy
          refine ⟨List.pairwise_cons.mpr ⟨?_,u⟩,?_⟩
          · intro j hj
            rcases (v j).mp hj with jx | jy
            · exact px j jx
            rcases List.mem_cons.mp jy with rfl | jm
            · exact hab
            exact Nat.lt_trans hab (py j jm)
          · intro j; simp only [List.mem_cons,v]; grind
        · split
          · rename_i hba
            obtain ⟨u,v⟩ := ih (xs:=a::xs) (ys:=ys) (by simp; omega) hx ty
            refine ⟨List.pairwise_cons.mpr ⟨?_,u⟩,?_⟩
            · intro j hj
              rcases (v j).mp hj with jx | jy
              · rcases List.mem_cons.mp jx with rfl | jm
                · exact hba
                exact Nat.lt_trans hba (px j jm)
              exact py j jy
            · intro j; simp only [List.mem_cons,v]; grind
          · have e : a = b := by omega
            subst b
            obtain ⟨u,v⟩ := ih (xs:=xs) (ys:=ys) (by omega) tx ty
            refine ⟨List.pairwise_cons.mpr ⟨?_,u⟩,?_⟩
            · intro j hj
              exact ((v j).mp hj).elim (px j) (py j)
            · intro j; simp only [List.mem_cons,v]; grind

def grow (x : Nat) (s : List Nat) :=
  combine (2*s.length) s (s.map (x+·))

theorem grow_spec (x : Nat) {s : List Nat} (h : Increasing s) :
    Increasing (grow x s) ∧
    ∀ v, v ∈ grow x s ↔ v ∈ s ∨ ∃ u ∈ s, x + u = v := by
  have hs : Increasing (s.map (x+·)) :=
    List.Pairwise.map _ (fun _ _ hx => Nat.add_lt_add_left hx x) h
  obtain ⟨a,b⟩ := combine_spec (k:=2*s.length) (by rw [List.length_map]; omega) h hs
  exact ⟨a,fun v => by rw [grow,b,List.mem_map]⟩

def supp : List Nat → List Nat
  | [] => [0]
  | x::xs => grow x (supp xs)

theorem ordered (l : List Nat) : Increasing (supp l) := by
  induction l with
  | nil => simp [supp,Increasing]
  | cons x xs ih => exact (grow_spec x ih).1

theorem step (x : Nat) (xs : List Nat) (v : Nat) :
    v ∈ supp (x::xs) ↔ v ∈ supp xs ∨ ∃ u ∈ supp xs, x + u = v :=
  (grow_spec x (ordered xs)).2 v

theorem zero_mem (l : List Nat) : 0 ∈ supp l := by
  induction l with
  | nil => simp [supp]
  | cons x xs ih => exact (step x xs 0).mpr (.inl ih)

theorem unique (l : List Nat) : (supp l).Nodup :=
  (ordered l).imp (fun h => Nat.ne_of_lt h)

abbrev width (l : List Nat) := (supp l).length

theorem pos (l : List Nat) : 0 < width l :=
  List.length_pos_of_mem (zero_mem l)

theorem grow_width (x : Nat) (l : List Nat) :
    width l ≤ width (x::l) ∧ width (x::l) ≤ 2*width l := by
  refine ⟨(unique l).length_le_of_subset (fun {_} h => (step _ _ _).mpr (.inl h)),?_⟩
  have sub : supp (x::l) ⊆ supp l ++ (supp l).map (x+·) := by
    intro v hv
    rw [List.mem_append,List.mem_map]
    exact (step _ _ _).mp hv
  simpa [width,Nat.two_mul] using (unique _).length_le_of_subset sub

theorem extend_width (a b : List Nat) :
    width b ≤ width (a++b) ∧ width (a++b) ≤ 2^a.length * width b := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨u,v⟩ := grow_width x (xs++b)
    simp only [List.cons_append,List.length_cons,Nat.pow_succ,Nat.mul_comm (2^xs.length) 2,
      Nat.mul_assoc]
    exact ⟨Nat.le_trans ih.1 u,Nat.le_trans v (Nat.mul_le_mul_left _ ih.2)⟩

theorem width_max (a : List Nat) : width a ≤ 2^a.length := by
  simpa [width,supp] using (extend_width a []).2

theorem mem_split (a b : List Nat) (t : Nat) :
    t ∈ supp (a ++ b) ↔ ∃ x ∈ supp a, ∃ y ∈ supp b, x+y=t := by
  induction a generalizing t with
  | nil => simp [supp]
  | cons x xs ih =>
    simp only [List.cons_append, step,ih]
    constructor
    · rintro (⟨u,hu,v,hv,rfl⟩|⟨w,⟨u,hu,v,hv,rfl⟩,rfl⟩)
      · exact ⟨u,Or.inl hu,v,hv,rfl⟩
      · exact ⟨x+u,Or.inr ⟨u,hu,rfl⟩,v,hv,Nat.add_assoc _ _ _⟩
    · rintro ⟨u,hu,v,hv,rfl⟩
      rcases hu with h|⟨w,hw,rfl⟩
      · exact .inl ⟨u,h,v,hv,rfl⟩
      · exact .inr ⟨w+v,⟨w,hw,v,hv,rfl⟩,(Nat.add_assoc _ _ _).symm⟩

theorem mask_spec {n : Nat} (f : Fin n → Nat) (t : Nat) :
    t ∈ supp (List.ofFn f) ↔
    ∃ S : Fin n → Bool, (List.ofFn (fun i => if S i then f i else 0)).sum = t := by
  induction n generalizing t with
  | zero => simp [supp]; omega
  | succ n ih =>
    rw [List.ofFn_succ,step]
    constructor
    · rintro (h|⟨u,h,rfl⟩)
      · obtain ⟨S,hs⟩ := (ih _ _).mp h
        refine ⟨Fin.cases false S,?_⟩
        simp only [List.ofFn_succ,List.sum_cons,Fin.cases_zero,Fin.cases_succ,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
        exact hs
      · obtain ⟨S,hs⟩ := (ih _ _).mp h
        refine ⟨Fin.cases true S,?_⟩
        simp only [List.ofFn_succ,List.sum_cons,Fin.cases_zero,Fin.cases_succ,↓reduceIte]
        exact congrArg (f 0 + ·) hs
    · rintro ⟨S,rfl⟩
      rw [List.ofFn_succ,List.sum_cons]
      have h := (ih (fun i => f i.succ) _).mpr ⟨fun i => S i.succ,rfl⟩
      cases e : S 0
      · simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_add]; exact .inl h
      · exact .inr ⟨_,h,rfl⟩

theorem exact_pair {n : Nat} (x : Instance n) (a b : List Nat)
    (h : List.ofFn x.a = a++b) :
    x.yes ↔ ∃ u ∈ supp a, ∃ v ∈ supp b, u+v=x.t := by
  change (∃ S : Fin n → Bool, (List.ofFn fun i => if S i then x.a i else 0).sum = x.t) ↔ _
  rw [← mask_spec,h,mem_split]

#print axioms Stage48.combine_spec
#print axioms Stage48.grow_spec
#print axioms Stage48.extend_width
#print axioms Stage48.mask_spec
#print axioms Stage48.exact_pair
end Stage48
