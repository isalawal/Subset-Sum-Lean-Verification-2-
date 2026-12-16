import Inverse50
/- Exact integer marginals for both bank levels. -/
namespace Stage50.Cost
open Finset Stage48 Stage49.Physical Stage49.Sampling
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6600
variable {T C Q H L B : ℕ}

theorem fibre {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (i : ι) (A : Finset α) (a : α) (ha : a ∈ A) :
    A.card * ((Fintype.piFinset (fun _ : ι => A)).filter fun v => v i = a).card =
      (Fintype.piFinset (fun _ : ι => A)).card := by
  let f := fun j : ι => if j = i then ({a}:Finset α) else A
  have he : ((Fintype.piFinset (fun _ : ι => A)).filter fun v => v i = a) =
      Fintype.piFinset f := by
    ext v
    rw [mem_filter,Fintype.mem_piFinset,Fintype.mem_piFinset]
    constructor
    · rintro ⟨h,hv⟩ j
      by_cases hji : j = i
      · simp [f,hji,hv]
      · simpa [f,hji] using h j
    · intro h
      have hv : v i = a := by simpa [f] using h i
      refine ⟨?_,hv⟩
      intro j
      by_cases hji : j = i
      · simpa [hji,hv] using ha
      · simpa [f,hji] using h j
  rw [he,Fintype.card_piFinset,Fintype.card_piFinset,
    ← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun _ => A.card) (mem_univ i)]
  have hs : (f i).card = 1 := by simp [f]
  rw [hs,one_mul]
  exact congrArg (A.card * ·) (prod_congr rfl (fun j hj => by simp [f,(mem_erase.mp hj).1]))

theorem column {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (i : ι) (A : Finset α) (g : α → ℕ) :
    let U := Fintype.piFinset (fun _ : ι => A)
    A.card * (∑ v ∈ U, g (v i)) = U.card * (∑ a ∈ A, g a) := by
  intro U
  have hp (v : ι → α) (h : v ∈ U) : v i ∈ A := Fintype.mem_piFinset.mp h i
  rw [← sum_fiberwise_of_maps_to hp (fun v => g (v i)),mul_sum,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have e : (∑ v ∈ U.filter (fun v => v i = a), g (v i)) =
      (∑ _ ∈ U.filter (fun v => v i = a), g a) :=
    sum_congr rfl fun _ h => congrArg _ (mem_filter.mp h).2
  rw [e,sum_const,smul_eq_mul,← Nat.mul_assoc]
  exact congrArg (· * g a) (fibre i A a ha)

theorem menu_pos (hl : 20 ≤ L) : 0 < (highPrimes (2^L)).card := by
  have h := dyadic_count L hl
  have ht : 0 < 2^L := by positivity
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0,mul_zero] at h
  omega

theorem cell (hl : 20 ≤ L) (j : Fin T × Fin C) (q : Fin Q) (g : Draw → ℕ) :
    let G := banks T C L Q
    (menu L).card * (∑ v ∈ G, g (v j q)) = G.card * (∑ a ∈ menu L, g a) := by
  intro G
  have hp : 0 < (tapes L Q).card := by
    have := menu_pos hl
    rw [tapes_card,Join.pairs]
    positivity
  have he : (tapes L Q).card * (∑ v ∈ G, g (v j q)) =
      G.card * (∑ b ∈ tapes L Q, g (b q)) := column j (tapes L Q) (fun b => g (b q))
  have he' : (menu L).card * (∑ b ∈ tapes L Q, g (b q)) =
      (tapes L Q).card * (∑ a ∈ menu L, g a) := column q (menu L) g
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [mul_left_comm,he,mul_left_comm _ G.card,he']
  ac_rfl

def batch (T C Q : ℕ) (cost : ℕ → Fin T × Fin C → Draw → ℕ) (P : ℕ) (b : Bank T C Q) :=
  ∑ j : Fin T × Fin C, ∑ q, cost P j (b j q)

theorem aggregate (hl : 20 ≤ L) (cost : ℕ → Fin T × Fin C → Draw → ℕ)
    (R : Finset ℕ) (D M : ℕ)
    (he : ∀ j, D * (∑ P ∈ R, ∑ p ∈ highPrimes (2^L),
       ∑ y ∈ range (2*2^L), cost P j (p,y)) ≤ (highPrimes (2^L)).card * M) :
    let G := banks T C L Q
    D*(2*2^L)*(∑ P ∈ R, ∑ b ∈ G, batch T C Q cost P b) ≤
      G.card*(T*C)*Q*M := by
  intro G
  let S := highPrimes (2^L)
  have hc (j : Fin T × Fin C) (q : Fin Q) :
      D*(2*2^L)*(∑ P ∈ R, ∑ b ∈ G, cost P j (b j q)) ≤ G.card*M := by
    apply Nat.le_of_mul_le_mul_left _ (menu_pos hl)
    rw [show (highPrimes (2^L)).card*(D*(2*2^L)*(∑ P ∈ R, ∑ b ∈ G, cost P j (b j q))) =
       D*((menu L).card*(∑ P ∈ R, ∑ b ∈ G, cost P j (b j q))) by rw [menu,card_product,card_range]; ring]
    have hrow (P : ℕ) : (menu L).card*(∑ b ∈ G, cost P j (b j q)) =
        G.card*(∑ p ∈ S, ∑ y ∈ range (2*2^L), cost P j (p,y)) := by
      rw [show (menu L).card*(∑ b ∈ G, cost P j (b j q)) =
        G.card*(∑ d ∈ menu L, cost P j d) from cell hl j q (cost P j)]
      rw [menu,sum_product]
    rw [mul_sum R _ (menu L).card]
    simp_rw [hrow]
    rw [←mul_sum,mul_left_comm]
    exact (Nat.mul_le_mul_left G.card (he j)).trans_eq (by ring)
  have exch (P : ℕ) : (∑ b ∈ G, batch T C Q cost P b) =
    ∑ j : Fin T × Fin C, ∑ q : Fin Q, ∑ b ∈ G, cost P j (b j q) := by
    unfold batch
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  simp_rw [exch]
  rw [sum_comm,mul_sum]
  refine le_trans (b := ∑ _ : Fin T × Fin C, ∑ _ : Fin Q, G.card*M) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun q _ => hc j q
  · simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin]
    exact le_of_eq (by ring)

#print axioms fibre
#print axioms column
#print axioms menu_pos
#print axioms cell
#print axioms aggregate
end
end Stage50.Cost
