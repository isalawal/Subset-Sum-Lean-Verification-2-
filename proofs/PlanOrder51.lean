import FiniteComposition51

/-! Compose the audited tree components into one adaptive reference-order
plan. The deterministic callbacks are to be instantiated by the shared
RAM and table refinements, not assumed to compute correct results.
No extra random word is consumed by a direct/empty pattern. -/
namespace Stage51.Probability
open Stage48.Randomness Stage49.Randomness Stage49.RAM
set_option maxHeartbeats 2200000

def residuePlan (d : Nat) : Nat → (List Nat → FinitePlan) → FinitePlan
  | 0,K => K []
  | n+1,K => .menu d (fun i => residuePlan d n (fun xs => K (i::xs)))

theorem residue_tape (d n : Nat) (K : List Nat → FinitePlan) :
    (residuePlan d n K).tape = residues d n (fun xs => (K xs).tape) := by
  induction n generalizing K with
  | zero => rfl
  | succ n ih =>
    rw [residuePlan,FinitePlan.tape,residues]
    congr 1
    funext i
    exact ih _

theorem residue_fits {W M R H A d : Nat} (hd : 0 < d) (hm : W%d ≤ M)
    (n : Nat) (K : List Nat → FinitePlan)
    (hk : ∀ xs, xs.length = n → (∀ x ∈ xs, x < d) → Fits W M R (K xs) H A) :
    Fits W M R (residuePlan d n K) (H+n) A := by
  induction n generalizing K with
  | zero => exact hk [] rfl (by simp)
  | succ n ih =>
    rw [residuePlan,←Nat.add_assoc]
    apply Fits.menu hd hm
    intro i hi
    apply ih
    intro xs hs hx
    apply hk
    · simp [hs]
    · intro x h
      rcases List.mem_cons.mp h with rfl|h
      · exact hi
      · exact hx x h

def tiePlan (B : Nat) : Nat → (List Nat → FinitePlan) → FinitePlan
  | 0,K => K []
  | n+1,K => .menu B (fun i => tiePlan B n (fun xs => K ((i+1)::xs)))

theorem tie_tape (B n : Nat) (K : List Nat → FinitePlan) :
    (tiePlan B n K).tape = tieMenus B n (fun xs => (K xs).tape) := by
  induction n generalizing K with
  | zero => rfl
  | succ n ih =>
    rw [tiePlan,FinitePlan.tape,tieMenus]
    congr 1
    funext i
    exact ih _

theorem tie_fits {W M R H A B : Nat} (hB : 0 < B) (hm : W%B ≤ M)
    (n : Nat) (K : List Nat → FinitePlan)
    (hk : ∀ xs, xs.length = n → (∀ x ∈ xs, 1 ≤ x ∧ x ≤ B) → Fits W M R (K xs) H A) :
    Fits W M R (tiePlan B n K) (H+n) A := by
  induction n generalizing K with
  | zero => exact hk [] rfl (by simp)
  | succ n ih =>
    rw [tiePlan,←Nat.add_assoc]
    apply Fits.menu hB hm
    intro i hi
    apply ih
    intro xs hs hx
    apply hk
    · simp [hs]
    · intro x h
      rcases List.mem_cons.mp h with rfl|h
      · omega
      · exact hx x h

def cutPlan : Nat → Nat → (List Bool → FinitePlan) → FinitePlan
  | 0,_,K => K []
  | d+1,s,K => .menu (d+1) (fun i =>
      if i < s then cutPlan d (s-1) (fun xs => K (true::xs))
      else cutPlan d s (fun xs => K (false::xs)))

theorem cut_tape (d s : Nat) (K : List Bool → FinitePlan) :
    (cutPlan d s K).tape = shuffle d s (fun xs => (K xs).tape) := by
  induction d generalizing s K with
  | zero => rfl
  | succ d ih =>
    rw [cutPlan,FinitePlan.tape,shuffle]
    congr 1
    funext i
    split <;> simp only [ih]

theorem cut_fits {W M R H A d s : Nat} (hs : s ≤ d) (hm : d ≤ M)
    (K : List Bool → FinitePlan)
    (hk : ∀ xs, xs.length = d → xs.count true = s → Fits W M R (K xs) H A) :
    Fits W M R (cutPlan d s K) (H+d) A := by
  induction d generalizing s K with
  | zero =>
    exact hk [] rfl (by simp; omega)
  | succ d ih =>
    rw [cutPlan,←Nat.add_assoc]
    apply Fits.menu (Nat.succ_pos _) (remainder_room (Nat.succ_pos _) hm)
    intro i hi
    split
    · apply ih (by omega) (by omega)
      intro xs hl hc
      apply hk
      · simp [hl]
      · simp [hc]; omega
    · apply ih (by omega) (by omega)
      intro xs hl hc
      exact hk _ (by simp [hl]) (by simp [hc])

def openPlan (n B : Nat) (K : List Nat → List Bool → FinitePlan) :=
  tiePlan B n (fun u => cutPlan (2*middle n) (middle n) (K u))

theorem open_tape (n B : Nat) (K : List Nat → List Bool → FinitePlan) :
    (openPlan n B K).tape = openingTree n B (fun u a => (K u a).tape) := by
  unfold openPlan openingTree
  rw [tie_tape]
  congr 1
  funext u
  exact cut_tape _ _ _

theorem open_fits {W M R H A n B : Nat} (hB : 0 < B) (hm : W%B ≤ M)
    (hc : 2*middle n ≤ M) (K : List Nat → List Bool → FinitePlan)
    (hk : ∀ u, u.length = n → (∀ x ∈ u, 1 ≤ x ∧ x ≤ B) →
      ∀ a, a.length = 2*middle n → a.count true = middle n →
      Fits W M R (K u a) H A) :
    Fits W M R (openPlan n B K) (H+2*middle n+n) A := by
  unfold openPlan
  apply tie_fits hB hm
  intro u hu hr
  exact cut_fits (by omega) hc (K u) (hk u hu hr)

def primePlan (n L : Nat) (K : Nat → FinitePlan) : FinitePlan :=
  .capped (2^L) (primeTest L) (attempts n L) (fun z => K (candidate L z))

def bankPlan (n L : Nat) : Nat → (List (Nat × Nat) → FinitePlan) → FinitePlan
  | 0,K => K []
  | q+1,K => primePlan n L (fun p => .menu (2*2^L)
      (fun y => bankPlan n L q (fun xs => K ((p,y)::xs))))

theorem bank_tape (n L q : Nat) (K : List (Nat × Nat) → FinitePlan) :
    (bankPlan n L q K).tape = bank n L q (fun xs => (K xs).tape) := by
  induction q generalizing K with
  | zero => rfl
  | succ q ih =>
    rw [bankPlan,primePlan,FinitePlan.tape,bank,primeTrial,primeTree]
    congr 1
    funext i
    rw [FinitePlan.tape]
    congr 1
    funext y
    exact ih _

theorem bank_fits (density : PrimeDensityPremise) {n L w M H A : Nat}
    (hl : 20 ≤ L) (hw : L+1 ≤ w)
    (q : Nat) (K : List (Nat × Nat) → FinitePlan)
    (hk : ∀ xs, xs.length = q → Fits (2^w) M (2^(n^2/3)) (K xs) H A) :
    Fits (2^w) M (2^(n^2/3)) (bankPlan n L q K)
      (H+(1+attempts n L)*q) (A+q) := by
  induction q generalizing K with
  | zero => simpa [bankPlan] using hk [] rfl
  | succ q ih =>
    rw [bankPlan,Nat.mul_succ,←Nat.add_assoc H,←Nat.add_assoc (H+(1+attempts n L)*q)]
    rw [←Nat.add_assoc A]
    refine prime_fits (n := n) (w := w) (M := M)
      density hl (by omega) (fun p => .menu (2*2^L)
        (fun y => bankPlan n L q (fun xs => K ((p,y)::xs)))) ?_
    intro z hz hg
    have hm : 2^w%(2*2^L) ≤ M := by
      rw [Nat.mul_comm 2,←Nat.pow_succ,dyadic_draw hw]; omega
    apply Fits.menu (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hm
    intro y hy
    exact ih _ (fun xs h => hk _ (by simp [h]))

def labelsPlan (P : Nat) : List Odds → (List Nat → FinitePlan) → FinitePlan
  | [],K => K []
  | a::as,K => .menu a.den (fun i => .menu P (fun y =>
      labelsPlan P as (fun xs => K ((if i < a.num then y else P)::xs))))

theorem labels_tape (P : Nat) (as : List Odds) (K : List Nat → FinitePlan) :
    (labelsPlan P as K).tape = labels P as (fun xs => (K xs).tape) := by
  induction as generalizing K with
  | nil => rfl
  | cons a as ih =>
    rw [labelsPlan,FinitePlan.tape,labels,label]
    congr 1
    funext i
    rw [FinitePlan.tape]
    congr 1
    funext y
    exact ih _

theorem labels_fits {W M R H A P : Nat} (hp : 0 < P) (hm : W%P ≤ M)
    (as : List Odds) (ha : ∀ a ∈ as, 0 < a.den ∧ W%a.den ≤ M)
    (K : List Nat → FinitePlan)
    (hk : ∀ xs, xs.length = as.length → (∀ x ∈ xs, x ≤ P) → Fits W M R (K xs) H A) :
    Fits W M R (labelsPlan P as K) (H+2*as.length) A := by
  induction as generalizing K with
  | nil => exact hk [] rfl (by simp)
  | cons a as ih =>
    have h := ha a (by simp)
    rw [labelsPlan,List.length_cons,Nat.mul_succ,←Nat.add_assoc H,
      show H+2*as.length+2 = H+2*as.length+1+1 by omega]
    apply Fits.menu h.1 h.2
    intro i hi
    apply Fits.menu hp hm
    intro y hy
    apply ih (fun a ha' => ha a (List.mem_cons_of_mem _ ha'))
    intro xs hl hx
    apply hk
    · simp [hl]
    · intro x hx'
      rcases List.mem_cons.mp hx' with rfl|hx'
      · split <;> omega
      · exact hx _ hx'

def ranksPlan (P samples : Nat) (direct : Bool) (K : List Nat → FinitePlan) :=
  if P=0 then K [] else if direct then K (List.range P) else residuePlan P samples K

theorem ranks_tape (P samples : Nat) (direct : Bool) (K : List Nat → FinitePlan) :
    (ranksPlan P samples direct K).tape = rankTree P samples direct (fun xs => (K xs).tape) := by
  unfold ranksPlan rankTree
  split
  · rfl
  · split
    · rfl
    · exact residue_tape _ _ _

theorem ranks_fits {W M R H A P N : Nat} (hm : 0 < P → W%P ≤ M)
    (direct : Bool) (K : List Nat → FinitePlan)
    (hk : ∀ xs, Fits W M R (K xs) H A) :
    Fits W M R (ranksPlan P N direct K) (H+N) A := by
  unfold ranksPlan
  by_cases he : P=0
  · rw [if_pos he]
    exact Fits.pad (hk []) (by omega) (by omega)
  · rw [if_neg he]
    split
    · exact Fits.pad (hk _) (by omega) (by omega)
    · have hp : 0 < P := Nat.pos_of_ne_zero he
      exact residue_fits hp (hm hp) _ _ (fun xs _ _ => hk xs)

/-- One checksum pattern, in physical order. The label-dependent menu
is either rejected, empty, direct, or sampled. All ranks (including
ineligible ones) are passed to K; no retry on an ineligible rank. -/
structure PatternSpec where
  odds : List Odds
  samples : Nat
  matchMenu : List Nat → Option (Nat × Bool)

abbrev PatternHistory := List Nat × List Nat

def patternPlan (P : Nat) (s : PatternSpec) (K : PatternHistory → FinitePlan) :=
  labelsPlan P s.odds (fun xs =>
    match s.matchMenu xs with
    | none => .leaf false
    | some (d,direct) => ranksPlan d s.samples direct (fun rs => K (xs,rs)))

def patternSequence (P : Nat) : List PatternSpec → (List PatternHistory → FinitePlan) → FinitePlan
  | [],K => K []
  | s::ss,K => patternPlan P s (fun z => patternSequence P ss (fun zs => K (z::zs)))

theorem pattern_fits {W M R H A P Z N : Nat} (hp : 0 < P) (hm : W%P ≤ M)
    (s : PatternSpec) (hz : s.odds.length ≤ Z) (hn : s.samples ≤ N)
    (ha : ∀ a ∈ s.odds, 0 < a.den ∧ W%a.den ≤ M)
    (hr : ∀ xs d direct, s.matchMenu xs = some (d,direct) → 0 < d → W%d ≤ M)
    (K : PatternHistory → FinitePlan) (hk : ∀ z, Fits W M R (K z) H A) :
    Fits W M R (patternPlan P s K) (H+N+2*Z) A := by
  unfold patternPlan
  apply Fits.pad (H := H+N+2*s.odds.length) (A := A) _ (by omega) (by omega)
  apply labels_fits hp hm s.odds ha
  intro xs _ _
  cases e : s.matchMenu xs with
  | none => exact Fits.leaf false _ _
  | some a =>
    rcases a with ⟨d,direct⟩
    exact Fits.pad (ranks_fits (hr _ _ _ e) direct _ (fun rs => hk (xs,rs)))
      (by omega) (by omega)

theorem patterns_fits {W M R H A P Z N : Nat} (hp : 0 < P) (hm : W%P ≤ M)
    (ss : List PatternSpec)
    (hs : ∀ s ∈ ss, s.odds.length ≤ Z ∧ s.samples ≤ N ∧
      (∀ a ∈ s.odds, 0 < a.den ∧ W%a.den ≤ M) ∧
      (∀ xs d direct, s.matchMenu xs = some (d,direct) → 0 < d → W%d ≤ M))
    (K : List PatternHistory → FinitePlan) (hk : ∀ zs, Fits W M R (K zs) H A) :
    Fits W M R (patternSequence P ss K) (H+ss.length*(N+2*Z)) A := by
  induction ss generalizing K with
  | nil => simpa [patternSequence] using hk []
  | cons s ss ih =>
    obtain ⟨hz,hn,ha,hr⟩ := hs s (by simp)
    rw [patternSequence,List.length_cons,Nat.succ_mul,←Nat.add_assoc H,
      ←Nat.add_assoc (H+ss.length*(N+2*Z))]
    exact pattern_fits hp hm s hz hn ha hr _ (fun z =>
      ih (fun s hs' => hs s (List.mem_cons_of_mem _ hs')) _ (fun zs => hk (z::zs)))

/-- Alias bank precedes checksum; if deterministic alias processing aborts,
the leaf is false. Ghost draws after an earlier alias abort cannot turn
that history into a true leaf. The true-leaf trace is Agent1's obligation. -/
def rowPlan (n L q P : Nat)
    (spec : List (Nat × Nat) → Option (List PatternSpec))
    (K : List (Nat × Nat) → List PatternHistory → FinitePlan) :=
  bankPlan n L q (fun b => match spec b with
    | none => .leaf false
    | some ss => patternSequence P ss (K b))

theorem row_fits (density : PrimeDensityPremise) {n L w M P H A q J Z N : Nat}
    (hl : 20 ≤ L) (hw : L+1 ≤ w) (hp : 0 < P) (hm : 2^w%P ≤ M)
    (spec : List (Nat × Nat) → Option (List PatternSpec))
    (hs : ∀ b ss, b.length = q → spec b = some ss → ss.length ≤ J ∧
      ∀ s ∈ ss, s.odds.length ≤ Z ∧ s.samples ≤ N ∧
        (∀ a ∈ s.odds, 0 < a.den ∧ 2^w%a.den ≤ M) ∧
        (∀ xs d direct, s.matchMenu xs = some (d,direct) → 0 < d → 2^w%d ≤ M))
    (K : List (Nat × Nat) → List PatternHistory → FinitePlan)
    (hk : ∀ b zs, Fits (2^w) M (2^(n^2/3)) (K b zs) H A) :
    Fits (2^w) M (2^(n^2/3)) (rowPlan n L q P spec K)
      (H+J*(N+2*Z)+(1+attempts n L)*q) (A+q) := by
  unfold rowPlan
  apply bank_fits density hl hw
  intro b hb
  cases e : spec b with
  | none => exact Fits.leaf false _ _
  | some ss =>
    obtain ⟨hj,ht⟩ := hs b ss hb e
    exact Fits.pad (patterns_fits hp hm ss ht _ (hk b))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _) (by omega)

/-- Sequential probe history; phases are provided by probePhases, never
redrawn between rows. Per-row bounds may be overcharged uniformly. -/
def probeSequence {α : Type} (row : List Nat → (α → FinitePlan) → FinitePlan) :
    List (List Nat) → (List α → FinitePlan) → FinitePlan
  | [],K => K []
  | x::xs,K => row x (fun z => probeSequence row xs (fun zs => K (z::zs)))

theorem probes_fits {α : Type} {W M R H A h a : Nat}
    (row : List Nat → (α → FinitePlan) → FinitePlan)
    (hr : ∀ x K H' A', (∀ z, Fits W M R (K z) H' A') →
      Fits W M R (row x K) (H'+h) (A'+a))
    (xs : List (List Nat)) (K : List α → FinitePlan)
    (hk : ∀ zs, Fits W M R (K zs) H A) :
    Fits W M R (probeSequence row xs K) (H+xs.length*h) (A+xs.length*a) := by
  induction xs generalizing K with
  | nil => simpa [probeSequence] using hk []
  | cons x xs ih =>
    rw [probeSequence,List.length_cons,Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc H,←Nat.add_assoc A]
    exact hr x _ _ _ (fun z => ih _ (fun zs => hk (z::zs)))

/-- One primary prime, n phase words, then all n+1 translated residuals. -/
def sharedPlan (n L : Nat) (K : Nat → List (List Nat) → FinitePlan) :=
  primePlan n L (fun P => residuePlan P n (fun x => K P (probePhases P n x)))

theorem shared_tape (n L : Nat) (K : Nat → List (List Nat) → FinitePlan) :
    (sharedPlan n L K).tape = sharedPhaseTree L (attempts n L) n
      (fun P xs => (K P xs).tape) := by
  unfold sharedPlan primePlan sharedPhaseTree primePhaseTree primeTree
  rw [FinitePlan.tape]
  congr 1
  funext i
  exact residue_tape _ _ _

theorem shared_fits (density : PrimeDensityPremise) {n L w M H A : Nat}
    (hl : 20 ≤ L) (hw : L ≤ w)
    (K : Nat → List (List Nat) → FinitePlan)
    (hp : ∀ z, z < 2^L → primeTest L z = true → 0 < candidate L z ∧ 2^w%candidate L z ≤ M)
    (hk : ∀ P xs, Fits (2^w) M (2^(n^2/3)) (K P xs) H A) :
    Fits (2^w) M (2^(n^2/3)) (sharedPlan n L K)
      (H+n+attempts n L) (A+1) := by
  unfold sharedPlan primePlan
  refine prime_fits (n := n) (w := w) (M := M) density hl hw
    (fun P => residuePlan P n (fun x => K P (probePhases P n x))) ?_
  intro z hz hg
  exact residue_fits (hp z hz hg).1 (hp z hz hg).2 _ _ (fun xs _ _ => hk _ _)

/-- Deterministic interfaces from the fixed reference implementation.
A failed guard is false; a successful direct route draws no prime. The
alias trial count is TOTAL per residual, including targets and carries.
No premise asserts that these callbacks already have their RAM trace or
score certificates. -/
abbrev RowHistory := List (Nat × Nat) × List PatternHistory

structure CandidateSpec where
  route : List Nat → List Bool → Sum Bool Nat
  patterns : List Nat → List Bool → Nat → List Nat →
    List (Nat × Nat) → Option (List PatternSpec)
  accept : List Nat → List Bool → Nat → List (List Nat) → List RowHistory → Bool

def candidatePlan (n B : Nat) (s : CandidateSpec) : FinitePlan :=
  openPlan n B (fun u a =>
    match s.route u a with
    | .inl b => .leaf b
    | .inr q =>
      sharedPlan n (primary n) (fun P phases =>
        probeSequence (fun x K => rowPlan n (secondary n) q P (s.patterns u a P x)
          (fun bank hs => K (bank,hs))) phases
          (fun hs => .leaf (s.accept u a P phases hs))))

def rowWords (n Q J Z N : Nat) :=
  J*(N+2*Z)+(1+attempts n (secondary n))*Q

def candidateWords (n Q J Z N : Nat) :=
  (n+1)*rowWords n Q J Z N+n+attempts n (primary n)+2*middle n+n

def candidateCalls (n Q : Nat) := (n+1)*Q+1

/-- The random resource obligations of the deterministic callbacks.
Empty match menus have no rank draw; the rank modulus bound applies
only to positive menu cardinalities (Nat.mod_zero is not a draw).
Z counts all label positions within one pattern (thus at most n times
the per-block row count). The sampled-rank cap N is per pattern.
These premises are checked before any good-event conditioning. -/
structure MenuBounds (n B w M Q J Z N : Nat) (s : CandidateSpec) : Prop where
  tiePos : 0 < B
  tieRoom : 2^w%B ≤ M
  cutRoom : 2*middle n ≤ M
  primeRoom : primary n ≤ w ∧ secondary n+1 ≤ w
  phaseRoom : ∀ z, z < 2^primary n → primeTest (primary n) z = true →
    0 < candidate (primary n) z ∧ 2^w%candidate (primary n) z ≤ M
  trials : ∀ u a q, s.route u a = .inr q → q ≤ Q
  tables : ∀ u a P x b ss, s.patterns u a P x b = some ss →
    ss.length ≤ J ∧ ∀ p ∈ ss, p.odds.length ≤ Z ∧ p.samples ≤ N ∧
      (∀ o ∈ p.odds, 0 < o.den ∧ 2^w%o.den ≤ M) ∧
      (∀ xs d direct, p.matchMenu xs = some (d,direct) → 0 < d → 2^w%d ≤ M)

/-- Complete plan certificate given the concrete menu contracts. All
n+1 rows share the primary and the same phase vector. No new hypotheses
about independence of probes or probability of success. -/
theorem candidate_fits (density : PrimeDensityPremise)
    {n B w M Q J Z N : Nat} (hn : 1024 ≤ n) (s : CandidateSpec)
    (h : MenuBounds n B w M Q J Z N s) :
    Fits (2^w) M (2^(n^2/3)) (candidatePlan n B s)
      (candidateWords n Q J Z N) (candidateCalls n Q) := by
  unfold candidatePlan candidateWords candidateCalls
  apply open_fits h.tiePos h.tieRoom h.cutRoom
  intro u hu ht a ha hc
  cases e : s.route u a with
  | inl b => exact Fits.leaf b _ _
  | inr q =>
    have hq := h.trials u a q e
    have hl := frozen_primes hn
    simp only [sharedPlan,primePlan]
    refine prime_fits (n := n) (w := w) (M := M) density hl.1 h.primeRoom.1
      (fun P => residuePlan P n (fun x =>
        probeSequence (fun phase K => rowPlan n (secondary n) q P (s.patterns u a P phase)
          (fun b rs => K (b,rs))) (probePhases P n x)
          (fun hs => .leaf (s.accept u a P (probePhases P n x) hs)))) ?_
    intro z hz hg
    let P := candidate (primary n) z
    have hp := h.phaseRoom z hz hg
    apply residue_fits hp.1 hp.2
    intro x hx hxs
    have rowBound (phase : List Nat) (K : RowHistory → FinitePlan) (H A : Nat)
        (hk : ∀ r, Fits (2^w) M (2^(n^2/3)) (K r) H A) :
        Fits (2^w) M (2^(n^2/3))
          (rowPlan n (secondary n) q P (s.patterns u a P phase) (fun b rs => K (b,rs)))
          (H+rowWords n Q J Z N) (A+Q) := by
      have hf := row_fits (H := H) (A := A) (q := q) (J := J) (Z := Z) (N := N)
        density hl.2.2.1 h.primeRoom.2 hp.1 hp.2
        (s.patterns u a P phase) (fun b ss _ he => h.tables u a P phase b ss he)
        (fun b rs => K (b,rs)) (fun b rs => hk (b,rs))
      unfold rowWords
      apply Fits.pad hf
      · simpa only [Nat.add_assoc] using
          Nat.add_le_add_left (Nat.mul_le_mul_left (1+attempts n (secondary n)) hq) (H+J*(N+2*Z))
      · exact Nat.add_le_add_left hq _
    have hh := probes_fits
      (fun phase K => rowPlan n (secondary n) q P (s.patterns u a P phase) (fun b rs => K (b,rs)))
      rowBound (probePhases P n x)
      (fun hs => FinitePlan.leaf (s.accept u a P (probePhases P n x) hs))
      (H := 0) (A := 0) (fun hs => Fits.leaf _ 0 0)
    simpa [probePhases,Nat.mul_comm] using hh

#print axioms candidate_fits

#print axioms residue_tape
#print axioms residue_fits
#print axioms tie_tape
#print axioms tie_fits
#print axioms cut_tape
#print axioms cut_fits
#print axioms open_tape
#print axioms open_fits
#print axioms bank_tape
#print axioms bank_fits
#print axioms labels_tape
#print axioms labels_fits
#print axioms ranks_tape
#print axioms ranks_fits
#print axioms pattern_fits
#print axioms patterns_fits
#print axioms row_fits
#print axioms probes_fits
#print axioms shared_tape
#print axioms shared_fits
end Stage51.Probability
