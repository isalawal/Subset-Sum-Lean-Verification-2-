import Tables50

/-! Independent uniform activation and residue draws, including the unused
residue for an inactive slot. The low digit and weights are fixed. The
translated residue is offset minus the drawn residue. -/
namespace Stage50.Shared.Labels
open Stage47 Stage48.Reduction Stage49.Sampling SubsetSumTransfer Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {P n D a : ℕ} [NeZero P]

def token (a : ℕ) (hd : 0 < D) (z : Fin P) : Law (Option (Fin P)) :=
  (Law.uniform (range D) (nonempty_range_iff.mpr hd.ne')).bind (fun j =>
    (Stage50.Shared.avg (Fin P)).bind (fun y => Law.certain
      (if j < a then some (z-y) else none)))

theorem activate (hd : 0 < D) (ha : a ≤ D) (z : Fin P) (f : Option (Fin P) → ℝ) :
    (token a hd z).ev f = ∑ t ∈ filterMenu, starLaw ((a:ℝ)/D) t * f t := by
  have e : (∑ y : Fin P, f (some (z-y))) = ∑ y : Fin P, f (some y) := by
    apply Fintype.sum_equiv (Equiv.subLeft z)
    intro x; rfl
  let g := fun j => (Stage50.Shared.avg (Fin P)).ev
    (fun y => f (if j < a then some (z-y) else none))
  have act (j : ℕ) (hj : j < a) : g j = (∑ y : Fin P, f (some y)) / P := by
    simp only [g,hj,if_true,mean,circleMean,e,Fintype.card_fin]
  have skip (j : ℕ) : g (a+j) = f none := by
    simp only [g,not_lt.mpr (Nat.le_add_right a j),if_false,Law.const]
  change (∑ j ∈ range D, g j)/(range D).card = _
  have hsum : (∑ j ∈ range D, g j) =
      a*((∑ y : Fin P, f (some y))/(P:ℝ)) + ((D:ℝ)-a)*f none := by
    rw [←Nat.add_sub_of_le ha,sum_range_add]
    have h : ∑ j ∈ range a, g j = ∑ _ ∈ range a, (∑ y : Fin P, f (some y))/(P:ℝ) :=
      sum_congr rfl (fun j hj => act j (mem_range.mp hj))
    simp only [h,skip,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub ha,Nat.add_sub_cancel_left,Nat.add_sub_of_le ha]
  rw [hsum,card_range,SubsetSumTransfer.star_sum]
  simp only [starLaw,Fintype.card_fin,←mul_sum]
  have hp : 0 < P := NeZero.pos _
  field_simp
  ring

def row (a : ℕ) (hd : 0 < D) (z : Fin n → Fin P) : List (Fin n) → Law (List (Option (Fin P)))
  | [] => Law.certain []
  | i :: is => (token a hd (z i)).bind (fun x =>
    (row a hd z is).bind (fun xs => Law.certain (x :: xs)))

theorem push (hd : 0 < D) (ha : a ≤ D) (z : Fin n → Fin P) (I : List (Fin n))
    (f : List (Option (Fin P)) → ℝ) :
    (row a hd z I).ev f =
    ∑ xs ∈ wholeTables (fun _ : Fin n => filterMenu) I,
      tableWeight (filterBase ((a:ℝ)/D)) I xs * f xs := by
  induction I generalizing f with
  | nil => simp [row,Law.certain,wholeTables,tableWeight]
  | cons i is ih =>
    rw [row,whole_sum_cons]
    simp only [Law.bind,Law.certain]
    rw [activate hd ha]
    apply sum_congr rfl
    intro x _
    rw [ih,mul_sum]
    apply sum_congr rfl
    intro xs _
    rw [tableWeight,filterBase,mul_assoc]

theorem hit (hd : 0 < D) (ha : a ≤ D) (z : Fin n → Fin P) (I : List (Fin n))
    (E : Finset (List (Option (Fin P)))) :
    (row a hd z I).ev (fun r => Law.indicator (r ∈ E)) =
    eventMass (wholeTables (fun _ : Fin n => filterMenu) I)
      (tableWeight (filterBase ((a:ℝ)/D)) I) E := by
  rw [push hd ha,eventMass]
  exact sum_congr rfl (fun xs _ => by by_cases h : xs ∈ E <;> simp [Law.indicator,h])

#print axioms activate
#print axioms push
#print axioms hit
end
end Stage50.Shared.Labels
