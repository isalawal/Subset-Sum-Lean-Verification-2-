import Keys
import Split
open scoped BigOperators
namespace SubsetSumAudit
theorem incidence_double_count {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α → β → Prop) [∀ x y, Decidable (P x y)] :
    (∑ x ∈ A, (B.filter (P x)).card) =
      ∑ y ∈ B, (A.filter fun x => P x y).card := by
  calc
    _ = ∑ x ∈ A, ∑ y ∈ B, if P x y then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_filter]
      simp
    _ = ∑ y ∈ B, ∑ x ∈ A, if P x y then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [← Finset.sum_filter]
      simp

section Occupancy
variable {α β π : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq π]

/-- Refining a map's fibers cannot reduce its number of distinct outputs. -/
theorem image_card_le_of_refinement (V : Finset α) (f : α → β) (g : α → π)
    (href : ∀ x ∈ V, ∀ y ∈ V, g x = g y → f x = f y) :
    (V.image f).card ≤ (V.image g).card := by
  classical
  have hex : ∀ z ∈ V.image f, ∃ x ∈ V, f x = z := fun z hz => Finset.mem_image.mp hz
  by_cases hV : V.Nonempty
  · obtain ⟨x0, hx0⟩ := hV
    let rep : β → α := fun z => if hz : z ∈ V.image f then Classical.choose (hex z hz) else x0
    have hr : ∀ z ∈ V.image f, rep z ∈ V ∧ f (rep z) = z := by
      intro z hz
      simpa only [rep, dif_pos hz] using Classical.choose_spec (hex z hz)
    let φ : β → π := fun z => g (rep z)
    have hm : ∀ z ∈ V.image f, φ z ∈ V.image g := by
      intro z hz
      exact Finset.mem_image.mpr ⟨rep z, (hr z hz).1, rfl⟩
    have hi : Set.InjOn φ (↑(V.image f) : Set β) := by
      intro z hz z' hz' he
      have hh := href (rep z) (hr z hz).1 (rep z') (hr z' hz').1 he
      rw [(hr z hz).2, (hr z' hz').2] at hh
      exact hh
    exact Finset.card_le_card_of_injOn φ hm hi
  · have he : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV
    simp [he]

/-- Number of values in a single hash bucket. -/
def bucket (V : Finset α) (f : α → β) (r : β) : ℕ :=
  (V.filter fun x => f x = r).card

/-- Ordered collision count, including the diagonal. -/
def collisionEnergy (V : Finset α) (f : α → β) : ℕ :=
  ∑ x ∈ V, bucket V f (f x)

theorem bucket_mass (V : Finset α) (f : α → β) :
    (∑ r ∈ V.image f, bucket V f r) = V.card := by
  classical
  unfold bucket
  rw [← incidence_double_count V (V.image f) (fun x r => f x = r)]
  have hrow : ∀ x ∈ V, ((V.image f).filter fun r => f x = r).card = 1 := by
    intro x hx
    have he : (V.image f).filter (fun r => f x = r) = {f x} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.2.symm
      · intro h
        subst r
        exact ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩
    rw [he, Finset.card_singleton]
  rw [Finset.sum_congr rfl hrow]
  simp

theorem bucket_energy (V : Finset α) (f : α → β) :
    (∑ r ∈ V.image f, (bucket V f r)^2) = collisionEnergy V f := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to (s := V) (t := V.image f) (g := f)
    (fun x hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    (fun x => bucket V f (f x))
  unfold collisionEnergy
  rw [← h]
  apply Finset.sum_congr rfl
  intro r hr
  have he : (∑ x ∈ V.filter (fun x => f x = r), bucket V f (f x)) =
      ∑ _x ∈ V.filter (fun x => f x = r), bucket V f r := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [he]
  simp [bucket, nsmul_eq_mul, pow_two]

/-- Cauchy–Schwarz gives the exact occupied-bucket lower bound. -/
theorem hash_occupancy (V : Finset α) (f : α → β) :
    V.card^2 ≤ (V.image f).card * collisionEnergy V f := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (V.image f)
    (fun _ : β => (1 : ℕ)) (bucket V f)
  simp only [one_mul, one_pow] at h
  rw [bucket_mass, bucket_energy] at h
  simpa using h

/-- Aggregate the Cauchy–Schwarz bound across all sampled hashes. -/
theorem family_occupancy (T : Finset π) (V : Finset α) (f : π → α → β) :
    (T.card * V.card)^2 ≤
      (∑ p ∈ T, (V.image (f p)).card) * (∑ p ∈ T, collisionEnergy V (f p)) := by
  classical
  -- Natural-number Cauchy–Schwarz: the cross terms satisfy H_p E_q + H_q E_p ≥ 2 b²,
  -- by AM–GM from (H_p E_p)(H_q E_q) ≥ b⁴.  No square roots are needed.
  let b := V.card
  let Hf : π → ℕ := fun p => (V.image (f p)).card
  let Ef : π → ℕ := fun p => collisionEnergy V (f p)
  have hb : ∀ p ∈ T, b^2 ≤ Hf p * Ef p := fun p _ => hash_occupancy V (f p)
  have hpair : ∀ p ∈ T, ∀ q ∈ T, 2*b^2 ≤ Hf p * Ef q + Hf q * Ef p := by
    intro p hp q hq
    have h1 := hb p hp
    have h2 := hb q hq
    have h12 : b^2 * b^2 ≤ (Hf p * Ef p) * (Hf q * Ef q) := Nat.mul_le_mul h1 h2
    have hxy : b^2 * b^2 ≤ (Hf p * Ef q) * (Hf q * Ef p) := by
      calc _ ≤ _ := h12
        _ = _ := by ring
    by_contra hlt
    push_neg at hlt
    have hsq : (Hf p * Ef q + Hf q * Ef p)^2 < (2*b^2)^2 := Nat.pow_lt_pow_left hlt (by norm_num)
    have amgm : ∀ x y : ℕ, 4*(x*y) ≤ (x+y)^2 := by
      intro x y; zify; nlinarith [sq_nonneg ((x:ℤ)-y)]
    have h4 := amgm (Hf p * Ef q) (Hf q * Ef p)
    have h5 : (2*b^2)^2 = 4*(b^2*b^2) := by ring
    omega
  have hcross : 2*((∑ p ∈ T, Hf p) * (∑ p ∈ T, Ef p)) =
      ∑ p ∈ T, ∑ q ∈ T, (Hf p * Ef q + Hf q * Ef p) := by
    rw [Finset.sum_mul_sum, two_mul]
    nth_rewrite 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_add_distrib]
  have hlow : ∑ p ∈ T, ∑ q ∈ T, (2*b^2) ≤
      ∑ p ∈ T, ∑ q ∈ T, (Hf p * Ef q + Hf q * Ef p) :=
    Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair p hp q hq
  have hconst : ∑ p ∈ T, ∑ q ∈ T, (2*b^2) = 2*(T.card * b)^2 := by
    simp [nsmul_eq_mul] <;> ring
  have h2 : 2*(T.card * b)^2 ≤ 2*((∑ p ∈ T, Hf p) * (∑ p ∈ T, Ef p)) := by
    rw [hcross, ← hconst]; exact hlow
  exact Nat.le_of_mul_le_mul_left h2 (by norm_num)

/-- Finite conversion of the total collision budget to a linear hit bound.
    q is a lower modulus scale, N bounds both q and the number of exact values.
    The energy hypothesis is a separate obligation, not an axiom. -/
theorem collision_budget_hit (T : Finset π) (V : Finset α) (f : π → α → β)
    (q C N : ℕ) (hq : q ≤ N) (hV : V.card ≤ N)
    (hE : q * (∑ p ∈ T, collisionEnergy V (f p)) ≤
      T.card * V.card * (q + C * V.card)) :
    q * T.card * V.card ≤ (1+C)*N * (∑ p ∈ T, (V.image (f p)).card) := by
  let b := T.card * V.card
  let H := ∑ p ∈ T, (V.image (f p)).card
  let E := ∑ p ∈ T, collisionEnergy V (f p)
  have hc : b^2 ≤ H*E := family_occupancy T V f
  have he : q*E ≤ b*(q+C*V.card) := hE
  have hsmall : q+C*V.card ≤ (1+C)*N := by
    have hmul := Nat.mul_le_mul_left C hV
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hbound : b*(q*b) ≤ b*((1+C)*N*H) := by
    calc
      _ = q*b^2 := by ring
      _ ≤ q*(H*E) := Nat.mul_le_mul_left q hc
      _ = H*(q*E) := by ring
      _ ≤ H*(b*(q+C*V.card)) := Nat.mul_le_mul_left H he
      _ ≤ H*(b*((1+C)*N)) := Nat.mul_le_mul_left H (Nat.mul_le_mul_left b hsmall)
      _ = _ := by ring
  have hf : q*b ≤ (1+C)*N*H := by
    by_cases hb : b = 0
    · simp [hb]
    · exact Nat.le_of_mul_le_mul_left hbound (Nat.pos_of_ne_zero hb)
  simpa only [b, H, Nat.mul_assoc] using hf
theorem family_energy_eq_pairs (T : Finset π) (V : Finset α) (f : π → α → β) :
    (∑ p ∈ T, collisionEnergy V (f p)) = ∑ x ∈ V, ∑ y ∈ V, pairCount T f y x := by
  classical
  calc
    _ = ∑ p ∈ T, ∑ x ∈ V, ∑ y ∈ V, if f p y = f p x then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      unfold collisionEnergy bucket
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_filter]
      simp
    _ = ∑ x ∈ V, ∑ p ∈ T, ∑ y ∈ V, if f p y = f p x then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      unfold pairCount
      rw [← Finset.sum_filter]
      simp

/-- A per-distinct-pair collision cap implies the total energy budget. -/
theorem pair_bound_energy (T : Finset π) (V : Finset α) (f : π → α → β) (q C : ℕ)
    (hc : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → q * pairCount T f x y ≤ C*T.card) :
    q * (∑ p ∈ T, collisionEnergy V (f p)) ≤ T.card * V.card * (q+C*V.card) := by
  classical
  rw [family_energy_eq_pairs, Finset.mul_sum]
  have hrow : ∀ x ∈ V, q * (∑ y ∈ V, pairCount T f y x) ≤ T.card*(q+C*V.card) := by
    intro x hx
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ y ∈ V, ((if y = x then q*T.card else 0) + C*T.card) := by
        apply Finset.sum_le_sum
        intro y hy
        by_cases he : y = x
        · subst y
          simp [pairCount]
        · simpa only [if_neg he, Nat.zero_add] using hc y hy x hx he
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [hx, nsmul_eq_mul]
        <;> ring
  calc
    _ ≤ ∑ _x ∈ V, T.card*(q+C*V.card) := Finset.sum_le_sum hrow
    _ = _ := by simp [nsmul_eq_mul] <;> ring

/-- Linear hit bound under the explicit distinct-pair collision assumption. -/
theorem pair_collision_hit (T : Finset π) (V : Finset α) (f : π → α → β) (q C N : ℕ)
    (hq : q ≤ N) (hV : V.card ≤ N)
    (hc : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → q * pairCount T f x y ≤ C*T.card) :
    q*T.card*V.card ≤ (1+C)*N*(∑ p ∈ T, (V.image (f p)).card) :=
  collision_budget_hit T V f q C N hq hV (pair_bound_energy T V f q C hc)
end Occupancy

end SubsetSumAudit
#print axioms SubsetSumAudit.pair_collision_hit
