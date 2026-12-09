import Target
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

private abbrev CircleAlgebra := C(Circle, ℂ)

private noncomputable def coordinate : CircleAlgebra :=
  ⟨fun t => (t : ℂ), continuous_subtype_val⟩

private noncomputable def rootCoefficient : ℂ := Complex.I * (Real.sqrt 3 : ℂ) / 2

private theorem rootCoefficient_sq : rootCoefficient ^ 2 = (-3 / 4 : ℂ) := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  unfold rootCoefficient
  rw [div_pow, mul_pow, Complex.I_sq, hs]
  norm_num

private noncomputable def splitRoots : Fin 3 → CircleAlgebra :=
  ![coordinate + 1,
    ContinuousMap.const Circle (-1 / 2 : ℂ) * (coordinate + 1) +
      ContinuousMap.const Circle rootCoefficient * (coordinate - 1),
    ContinuousMap.const Circle (-1 / 2 : ℂ) * (coordinate + 1) -
      ContinuousMap.const Circle rootCoefficient * (coordinate - 1)]

private theorem cubic_derivative (w : CircleAlgebra) (t : Circle) :
    (KrishnaStrongSmale.evalAndDeriv splitRoots w).2 t =
      3 * (w t ^ 2 - (t : ℂ)) := by
  simp [KrishnaStrongSmale.evalAndDeriv, List.ofFn_succ, splitRoots, coordinate]
  linear_combination (-(↑t - 1) ^ 2 : ℂ) * rootCoefficient_sq

private theorem no_continuous_square_root (w : CircleAlgebra)
    (hw : ∀ t : Circle, w t ^ 2 = (t : ℂ)) : False := by
  let g : Circle → ℂ := fun t => w (t ^ 2) / (t : ℂ)
  have hg : Continuous g :=
    (w.continuous.comp (continuous_id.pow 2)).div continuous_subtype_val Circle.coe_ne_zero
  have hsq (t : Circle) : g t ^ 2 = 1 := by
    dsimp [g]
    rw [div_pow, hw, Circle.coe_pow, div_self (pow_ne_zero _ t.coe_ne_zero)]
  have hs (t : Circle) : g t = 1 ∨ g t = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simpa only [one_pow] using hsq t
  have hflip : g (-(1 : Circle)) = -g 1 := by
    have harg : (-(1 : Circle)) ^ 2 = (1 : Circle) ^ 2 := by
      apply Circle.ext
      simp
    dsimp [g]
    rw [harg, div_neg]
  have hr (t : Circle) : (g t).re = 1 ∨ (g t).re = -1 := by
    rcases hs t with h | h <;> simp [h]
  have hzero : (0 : ℝ) ∈ Set.range (fun t => (g t).re) := by
    apply mem_range_of_exists_le_of_exists_ge (Complex.continuous_re.comp hg)
    · rcases hs 1 with h | h
      · exact ⟨-1, by simp [hflip, h]⟩
      · exact ⟨1, by simp [h]⟩
    · rcases hs 1 with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [hflip, h]⟩
  obtain ⟨t, ht⟩ := hzero
  have hz : (g t).re = 0 := ht
  rcases hr t with h | h <;> linarith

private theorem cubic_no_critical_point (w : CircleAlgebra) :
    (KrishnaStrongSmale.evalAndDeriv splitRoots w).2 ≠ 0 := by
  intro hw
  apply no_continuous_square_root w
  intro t
  have he := congrArg (fun f : CircleAlgebra => f t) hw
  change (KrishnaStrongSmale.evalAndDeriv splitRoots w).2 t = 0 at he
  rw [cubic_derivative, mul_eq_zero] at he
  exact sub_eq_zero.mp (he.resolve_left (by norm_num))

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨w, hw, _⟩ := h CircleAlgebra 1 splitRoots 0 (cubic_no_critical_point 0)
  exact cubic_no_critical_point w hw
