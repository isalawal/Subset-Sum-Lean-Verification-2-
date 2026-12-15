import PrimitiveChar51
import PrimitiveMean51

/-! Actual Circle.tilted/test integer formulas at N=min(P,1024).
Exact node expressions use the same characters, with no rounding.
The link to Stage48.Eval.score_gap is a separate theorem. -/
namespace GateB.Numerics
open Finset
noncomputable section
set_option maxHeartbeats 4000000

theorem waveExact_bound (a : List Int) (u : ℂ) (hu : ‖u‖=1)
    (ha : coeffSize a≤364000000) :
    |waveExact u a|≤364/100 := by
  unfold waveExact
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤100000000),div_le_iff₀ (by norm_num : (0:ℝ)<100000000)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let f : ℕ→ℝ := fun j=>|(waveEntry a j:ℝ)|+|(waveEntry a (j+16):ℝ)|
  have h (j : ℕ) (_ : j∈range 16) :
      |(waveEntry a j:ℝ)*(u^(j+1)).re+(waveEntry a (j+16):ℝ)*(u^(j+1)).im|≤f j := by
    have n : ‖u^(j+1)‖=1 := by rw [norm_pow,hu,one_pow]
    have r := Complex.abs_re_le_norm (u^(j+1))
    have i := Complex.abs_im_le_norm (u^(j+1))
    rw [n] at r i
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    dsimp [f]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) r) (mul_le_of_le_one_right (abs_nonneg _) i)
  refine (sum_le_sum h).trans ?_
  have hs : (∑ j∈range 16, f j)≤364000000 := by
    dsimp [f]
    unfold coeffSize at ha
    exact_mod_cast ha
  exact hs.trans (by norm_num)

def circleSize (P : ℕ) := min P 1024

def nodeInt (P j : ℕ) : IPair := char160 j (circleSize P)
def nodeExact (P j : ℕ) : ℂ := unitChar j (circleSize P)
def nodeWaveInt (P : ℕ) (a : List Int) (j : ℕ) := waveInt (nodeInt P j) a
def nodeWaveExact (P : ℕ) (a : List Int) (j : ℕ) := waveExact (nodeExact P j) a

def shiftedInt (P : ℕ) (x : Int) (j : ℕ) :=
  waveInt (roundMul (char160 x P) (nodeInt P j)) rFrozen
def shiftedExact (P : ℕ) (x : Int) (j : ℕ) :=
  waveExact (unitChar x P*nodeExact P j) rFrozen

def testKappaInt (P : ℕ) (y : Int) (a : List Int) := kappaInt (waveInt (char160 y P) a)
def testKappaExact (P : ℕ) (y : Int) (a : List Int) := kappaReal*waveExact (unitChar y P) a

def circleLogNorm (P : ℕ) (a : List Int) :=
  lgInt (near (normalizerInt (circleSize P) (nodeWaveInt P a)) (circleSize P)).toNat

def circleRaw (P : ℕ) (x y : Int) : Fin 5→Int :=
  let N := circleSize P
  let r := shiftedInt P x
  let s := nodeWaveInt P sFrozen
  let c := massInt N r s
  let hr := weightInt N r s r
  let hs := weightInt N r s s
  gridScores c hr hs (lgInt (near c N).toNat)
    (circleLogNorm P rFrozen) (circleLogNorm P sFrozen)
    (testKappaInt P y rFrozen) (testKappaInt P y sFrozen)

def circleTestScores (P : ℕ) (x y : Int) : Fin 5→Int :=
  fun i=>asTest (circleRaw P x y i)

def gridIdeal (P : ℕ) (x y : Int) : Fin 5→ℝ :=
  let N := circleSize P
  let r := shiftedExact P x
  let s := nodeWaveExact P sFrozen
  let C := exactMass N r s
  exactScores (exactWeighted N r s r/C) (exactWeighted N r s s/C)
    (Real.log C/Real.log 2)
    (Real.log (exactNorm N (nodeWaveExact P rFrozen))/Real.log 2)
    (Real.log (exactNorm N s)/Real.log 2)
    (testKappaExact P y rFrozen) (testKappaExact P y sFrozen)

private theorem circleSize_pos (P : ℕ) (hp : 0<P) : 0<circleSize P := by unfold circleSize; omega

theorem node_wave_accuracy (P : ℕ) (hp : 0<P) (a : List Int) (ha : coeffSize a≤364000000) (j : ℕ) :
    |(nodeWaveInt P a j:ℝ)/scoreScale-nodeWaveExact P a j|≤1024/scoreScale := by
  have hn : (0:Int)<circleSize P := by exact_mod_cast circleSize_pos P hp
  have h := char160_accuracy (j:Int) (circleSize P) hn
  have h' : ‖decodePair (nodeInt P j)-nodeExact P j‖≤6/scoreScale := by
    exact h.trans (by norm_num [scoreScale])
  exact wave_accuracy _ _ _ (unitChar_norm _ _) h' ha

theorem shifted_wave_accuracy (P : ℕ) (hp : 0<P) (x : Int) (j : ℕ) :
    |(shiftedInt P x j:ℝ)/scoreScale-shiftedExact P x j|≤1024/scoreScale := by
  have hn : (0:Int)<circleSize P := by exact_mod_cast circleSize_pos P hp
  have hP : (0:Int)<P := by exact_mod_cast hp
  have h := shifted_accuracy (char160 x P) (nodeInt P j) (unitChar x P) (nodeExact P j)
    (unitChar_norm _ _) (unitChar_norm _ _) (char160_accuracy _ _ hP) (char160_accuracy _ _ hn)
  have n : ‖unitChar x P*nodeExact P j‖=1 := by rw [norm_mul,unitChar_norm]; simp [nodeExact,unitChar_norm]
  exact wave_accuracy _ _ _ n h frozen_coeff_sizes.1

theorem circle_test_kappa_accuracy (P : ℕ) (hp : 0<P) (y : Int)
    (a : List Int) (ha : coeffSize a≤364000000) :
    |(testKappaInt P y a:ℝ)/scoreScale-testKappaExact P y a|≤4096/scoreScale := by
  have hP : (0:Int)<P := by exact_mod_cast hp
  have h := char160_accuracy y P hP
  exact kappa_accuracy _ _ (wave_accuracy _ _ _ (unitChar_norm _ _) (h.trans (by norm_num [scoreScale])) ha)

theorem circle_norm_log_accuracy (P : ℕ) (hp : 0<P) (a : List Int) (ha : coeffSize a≤364000000) :
    |(circleLogNorm P a:ℝ)/2^160-
      Real.log (exactNorm (circleSize P) (nodeWaveExact P a))/Real.log 2|≤1/2^119 := by
  let N := circleSize P
  have hN : 0<N := circleSize_pos P hp
  have b (j : ℕ) (_ : j<N) : |nodeWaveExact P a j|≤364/100 :=
    waveExact_bound _ _ (unitChar_norm _ _) ha
  have e := norm_mean_accuracy N hN (nodeWaveInt P a) (nodeWaveExact P a) b
    (fun j _=>node_wave_accuracy P hp a ha j)
  have g := exactNorm_bounds N hN (nodeWaveExact P a) b
  exact actual_mean_log_accuracy N hN _ _ g.1 g.2 e

/-- All seven input premises of GridScoreBridge51 are now derived from
the same actual node evaluator and exact real grid. -/
theorem circle_raw_accuracy (P : ℕ) (hp : 0<P) (x y : Int) :
    ∀ i, |(circleRaw P x y i:ℝ)/scoreScale-gridIdeal P x y i|≤1/2^114 := by
  let N := circleSize P
  let r := shiftedInt P x
  let s := nodeWaveInt P sFrozen
  let R := shiftedExact P x
  let T := nodeWaveExact P sFrozen
  have hN : 0<N := circleSize_pos P hp
  have hR (j : ℕ) (_ : j<N) : |R j|≤364/100 := by
    apply waveExact_bound _ _ _ frozen_coeff_sizes.1
    rw [norm_mul,unitChar_norm]
    simp [nodeExact,unitChar_norm]
  have hT (j : ℕ) (_ : j<N) : |T j|≤364/100 := waveExact_bound _ _ (unitChar_norm _ _) frozen_coeff_sizes.2
  have hr (j : ℕ) (_ : j<N) : |(r j:ℝ)/scoreScale-R j|≤1024/scoreScale := shifted_wave_accuracy P hp x j
  have hs (j : ℕ) (_ : j<N) : |(s j:ℝ)/scoreScale-T j|≤1024/scoreScale := node_wave_accuracy P hp sFrozen frozen_coeff_sizes.2 j
  obtain ⟨cp,cr⟩ := actual_weighted_ratio N hN r s r R T R hR hT hR hr hs hr
  obtain ⟨_,cs⟩ := actual_weighted_ratio N hN r s s R T T hR hT hT hr hs hs
  have cm := mass_mean_accuracy N hN r s R T hR hT hr hs
  have cb := exactMass_bounds N hN R T hR hT
  have cl := actual_mean_log_accuracy N hN _ _ cb.1 cb.2 cm
  have rl := circle_norm_log_accuracy P hp rFrozen frozen_coeff_sizes.1
  have sl := circle_norm_log_accuracy P hp sFrozen frozen_coeff_sizes.2
  have kr := circle_test_kappa_accuracy P hp y rFrozen frozen_coeff_sizes.1
  have ks := circle_test_kappa_accuracy P hp y sFrozen frozen_coeff_sizes.2
  unfold scoreScale at kr ks
  exact actual_grid_from_components _ _ _ _ _ _ _ _ cp _ _ _ _ _ _ _ cr cs cl rl sl
    (kr.trans (by norm_num)) (ks.trans (by norm_num))

#print axioms waveExact_bound
#print axioms node_wave_accuracy
#print axioms shifted_wave_accuracy
#print axioms circle_test_kappa_accuracy
#print axioms circle_norm_log_accuracy
#print axioms circle_raw_accuracy
end
end GateB.Numerics
