import LayerTransfer
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Stage 6B: exact finite occupancy and the unconditional small-layer theorem.
Draft for external Lean 4.19.0 / Mathlib v4.19.0 verification. -/
open scoped BigOperators
namespace SmallLayer
namespace Cube

section Occupancy
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def occupancyBucket (V : Finset α) (f : α → β) (r : β) : ℕ :=
  (V.filter fun x => f x = r).card

def occupancyEnergy (V : Finset α) (f : α → β) : ℕ :=
  ∑ x ∈ V, occupancyBucket V f (f x)

theorem occupancy_mass (V : Finset α) (f : α → β) :
    (∑ r ∈ V.image f, occupancyBucket V f r) = V.card := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to (s := V) (t := V.image f) (g := f)
    (fun x hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩) (fun _ => (1 : ℕ))
  simpa only [occupancyBucket, Finset.sum_const, nsmul_eq_mul, mul_one] using h

theorem occupancy_energy (V : Finset α) (f : α → β) :
    (∑ r ∈ V.image f, (occupancyBucket V f r)^2) = occupancyEnergy V f := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to (s := V) (t := V.image f) (g := f)
    (fun x hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    (fun x => occupancyBucket V f (f x))
  unfold occupancyEnergy
  rw [← h]
  apply Finset.sum_congr rfl
  intro r hr
  have he : (∑ x ∈ V.filter (fun x => f x = r), occupancyBucket V f (f x)) =
      ∑ _x ∈ V.filter (fun x => f x = r), occupancyBucket V f r := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [he]
  simp [occupancyBucket, nsmul_eq_mul, pow_two]

theorem occupancy_cauchy (V : Finset α) (f : α → β) :
    V.card^2 ≤ (V.image f).card * occupancyEnergy V f := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (V.image f)
    (fun _ : β => (1 : ℕ)) (occupancyBucket V f)
  simp only [one_mul, one_pow] at h
  rw [occupancy_mass, occupancy_energy] at h
  simpa using h

/-- Exact correspondence between energy and ordered pairs with equal values. -/
theorem occupancy_pair_count (V : Finset α) (f : α → β) :
    ((V ×ˢ V).filter (fun P => f P.1 = f P.2)).card = occupancyEnergy V f := by
  classical
  let C := (V ×ˢ V).filter (fun P => f P.1 = f P.2)
  have h := Finset.sum_fiberwise_of_maps_to (s := C) (t := V) (g := Prod.fst)
    (fun P hP => (Finset.mem_product.mp (Finset.mem_filter.mp hP).1).1)
    (fun _ => (1 : ℕ))
  have hf : ∀ x ∈ V, (C.filter (fun P => P.1 = x)).card = occupancyBucket V f (f x) := by
    intro x hx
    let F := C.filter (fun P => P.1 = x)
    have hi : Set.InjOn Prod.snd (↑F : Set (α × α)) := by
      intro P hP Q hQ he
      have hp := (Finset.mem_filter.mp (show P ∈ F from hP)).2
      have hq := (Finset.mem_filter.mp (show Q ∈ F from hQ)).2
      exact Prod.ext (hp.trans hq.symm) he
    have him : F.image Prod.snd = V.filter (fun y => f y = f x) := by
      ext y
      constructor
      · intro hy
        obtain ⟨P,hP,he⟩ := Finset.mem_image.mp hy
        obtain ⟨hp,hpx⟩ := Finset.mem_filter.mp (show P ∈ F from hP)
        obtain ⟨hp',ht⟩ := Finset.mem_filter.mp hp
        have hy' := (Finset.mem_product.mp hp').2
        change P.2 = y at he
        rw [he] at hy' ht
        rw [hpx] at ht
        exact Finset.mem_filter.mpr ⟨hy',ht.symm⟩
      · intro hy
        obtain ⟨hy,ht⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,ht.symm⟩,rfl⟩,rfl⟩
    change F.card = _
    rw [← Finset.card_image_of_injOn hi,him,occupancyBucket]
  have he : (∑ x ∈ V, ∑ _P ∈ C.filter (fun P => P.1 = x), (1 : ℕ)) = occupancyEnergy V f := by
    unfold occupancyEnergy
    apply Finset.sum_congr rfl
    intro x hx
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using hf x hx
  rw [he] at h
  simpa only [C,Finset.sum_const,nsmul_eq_mul,mul_one] using h.symm
end Occupancy

/-- On a fixed-cardinality layer, equality of tags is equality of sums. -/
theorem layer_pairs_eq (n k : ℕ) (w : ℕ → ℤ) :
    layerPairs (Finset.range n) w k =
      ((exactLayer n k) ×ˢ (exactLayer n k)).filter (fun P => sumWeight w P.1 = sumWeight w P.2) := by
  classical
  ext P
  constructor
  · intro hp
    obtain ⟨hp,hk⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb,ht⟩ := mem_collisionPairs.mp hp
    have hc : P.1.card = P.2.card := congrArg Prod.fst ht
    have hs : sumWeight w P.1 = sumWeight w P.2 := congrArg Prod.snd ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨ha,hk⟩,Finset.mem_powersetCard.mpr ⟨hb,hc.symm.trans hk⟩⟩,hs⟩
  · intro hp
    obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    obtain ⟨ha,hak⟩ := Finset.mem_powersetCard.mp ha
    obtain ⟨hb,hbk⟩ := Finset.mem_powersetCard.mp hb
    exact Finset.mem_filter.mpr ⟨mem_collisionPairs.mpr
      ⟨ha,hb,Prod.ext (hak.trans hbk.symm) hs⟩,hak⟩

theorem exact_layer_card (n k : ℕ) : (exactLayer n k).card = n.choose k := by
  simp [exactLayer,Finset.card_powersetCard]

theorem layer_occupancy (n k : ℕ) (w : ℕ → ℤ) :
    (n.choose k)^2 ≤ (layerSupport n k w).card * (layerPairs (Finset.range n) w k).card := by
  have h := occupancy_cauchy (exactLayer n k) (sumWeight w)
  rw [exact_layer_card, ← occupancy_pair_count, ← layer_pairs_eq] at h
  exact h

/-- Cancel a strictly positive common natural factor, without division. -/
theorem cancel_pos_factor (a b c : ℕ) (hc : 0 < c) (h : c*a ≤ c*b) : a ≤ b := by
  by_contra hn
  have ht : b < a := by omega
  have hh := Nat.mul_lt_mul_of_pos_left ht hc
  omega

/-- Compose occupancy and spectral transfer; the budget is the only parameter. -/
theorem layer_density_of_budget (n k B : ℕ) (w : ℕ → ℤ) (hk : 36*k ≤ n)
    (hB : B * spectralNumerator n w ≤ 2^n*6^n) :
    B * n.choose k ≤ 2^n * (layerSupport n k w).card := by
  let N := n.choose k
  let L := (layerSupport n k w).card
  let E := (layerPairs (Finset.range n) w k).card
  let Z := spectralNumerator n w
  have hN : 0 < N := Nat.choose_pos (by omega)
  have h6 : 0 < (6:ℕ)^n := by positivity
  have hocc : N^2 ≤ L*E := layer_occupancy n k w
  have htr : 6^n*E ≤ N*Z := layer_spectral_transfer n k w hk
  have hb : B*Z ≤ 2^n*6^n := hB
  have hh : (N*6^n)*(B*N) ≤ (N*6^n)*(2^n*L) := by
    calc
      _ = (B*6^n)*N^2 := by ring
      _ ≤ (B*6^n)*(L*E) := Nat.mul_le_mul_left _ hocc
      _ = (B*L)*(6^n*E) := by ring
      _ ≤ (B*L)*(N*Z) := Nat.mul_le_mul_left _ htr
      _ = (N*L)*(B*Z) := by ring
      _ ≤ (N*L)*(2^n*6^n) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  exact cancel_pos_factor _ _ _ (Nat.mul_pos hN h6) hh

/-- Stronger conclusion using the full hereditary collision-free family. -/
theorem independent_small_layer (n k : ℕ) (w : ℕ → ℤ) (hk : 36*k ≤ n) :
    (independentSets n w).card * n.choose k ≤ 2^n * (layerSupport n k w).card :=
  layer_density_of_budget n k _ w hk (independent_spectral_budget n w)

/-- Universal tagged small-layer density theorem. -/
theorem tagged_small_layer (n k : ℕ) (w : ℕ → ℤ) (hk : 36*k ≤ n) :
    (taggedSupport n w).card * n.choose k ≤ 2^n * (layerSupport n k w).card :=
  layer_density_of_budget n k _ w hk (tagged_spectral_budget n w)

/-- Universal untagged small-layer density theorem for arbitrary signed integers. -/
theorem universal_small_layer (n k : ℕ) (w : ℕ → ℤ) (hk : 36*k ≤ n) :
    (untaggedSupport n w).card * n.choose k ≤ 2^n * (layerSupport n k w).card := by
  exact (Nat.mul_le_mul_right _ (untagged_card_le_tagged n w)).trans (tagged_small_layer n k w hk)

#print axioms occupancy_mass
#print axioms occupancy_energy
#print axioms occupancy_cauchy
#print axioms occupancy_pair_count
#print axioms layer_pairs_eq
#print axioms exact_layer_card
#print axioms layer_occupancy
#print axioms cancel_pos_factor
#print axioms layer_density_of_budget
#print axioms independent_small_layer
#print axioms tagged_small_layer
#print axioms universal_small_layer
end Cube
end SmallLayer
